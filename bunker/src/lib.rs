//! Experimental host-only authorization model. No accounts, CPI, RPC, or custody.
//! No production activation. The caller must not treat a model result as a transaction.
#![forbid(unsafe_code)]

use sha2::{Digest, Sha256};
use solana_falcon512::{Falcon512Pubkey, Falcon512Signature};
use solana_xmss::{Signature as XmssSignature, VerifyingKey};

mod daily;
pub use daily::{DailyBudget, BudgetError};

pub type Id = [u8; 32];
pub type FalconKey = [u8; 897];
pub type XmssKey = [u8; 41];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    InvalidConfig, InvalidSignature, Duplicate, Frozen, Expired,
    InvalidAction, InvalidIndex, NotReady, Overflow, Replay, Pending, DailyBudget(BudgetError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context {
    pub genesis: Id,
    pub program: Id,
    pub vault: Id,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spend {
    pub destination: Id,
    pub lamports: u64,
}

fn hash(parts: &[&[u8]]) -> Id {
    let mut h = Sha256::new();
    for part in parts { h.update(part); }
    h.finalize().into()
}

/// Compressed Falcon, SHAKE256 only. No padded FN-DSA / TurboSHAKE fallback.
pub fn verify_falcon(key: &FalconKey, digest: &Id, signature: &[u8]) -> bool {
    let Ok(pk) = Falcon512Pubkey::<false>::try_from(key.as_slice()) else { return false };
    let Ok(sig) = Falcon512Signature::try_from(signature) else { return false };
    sig.verify(digest, &pk)
}

/// A successful result is the verified leaf index, not an authorization by itself.
fn verify_xmss(key: &XmssKey, digest: &Id, signature: &[u8]) -> Result<usize, Error> {
    let pk = VerifyingKey::ref_from_bytes(key).map_err(|_| Error::InvalidSignature)?;
    let sig = XmssSignature::ref_from_bytes(signature).map_err(|_| Error::InvalidSignature)?;
    let leaf = sig.leaf() as usize;
    if leaf >= 256 { return Err(Error::InvalidSignature); }
    pk.verify(digest, sig).map_err(|_| Error::InvalidSignature)?;
    Ok(leaf)
}

fn consume(bitmap: &mut [u8; 32], leaf: usize) -> Result<(), Error> {
    if leaf >= 256 { return Err(Error::InvalidSignature); }
    let mask = 1u8 << (leaf % 8);
    if bitmap[leaf / 8] & mask != 0 { return Err(Error::Replay); }
    bitmap[leaf / 8] |= mask;
    Ok(())
}

fn context_hash(ctx: Context) -> Id {
    hash(&[b"CLAWD/PQBUNKER/CONTEXT/v1", &ctx.genesis, &ctx.program, &ctx.vault])
}

/// Key possession challenge commits to the entire initial policy.
/// Roles: 0..2 Falcon; 3 spend XMSS; 4 freeze-only XMSS.
pub fn registration_digest(
    ctx: Context, keys: &[FalconKey; 3], spend_key: &XmssKey,
    guardian: &XmssKey, allowed: &Id, cap: u64, daily_limit: u64, delay: u64, role: u8,
) -> Id {
    hash(&[b"CLAWD/PQBUNKER/REGISTER/v2", &context_hash(ctx),
        &keys[0], &keys[1], &keys[2], spend_key, guardian, allowed,
        &cap.to_le_bytes(), &daily_limit.to_le_bytes(), &delay.to_le_bytes(), &[role]])
}

#[derive(Clone, Copy)]
struct Proposal {
    action: Spend,
    expiry: u64,
    approvals: u8,
    hybrid: bool,
    eta: Option<u64>,
}

/// Single outstanding proposal, fixed 2-of-3 plus distinct XMSS co-signer.
/// No recovery/rotation/unfreeze path in this research iteration.
pub struct Vault {
    ctx: Context,
    keys: [FalconKey; 3],
    spend_key: XmssKey,
    guardian: XmssKey,
    allowed: Id,
    cap: u64,
    budget: DailyBudget,
    delay: u64,
    nonce: u64,
    frozen: bool,
    spend_leaves: [u8; 32],
    guardian_leaves: [u8; 32],
    proposal: Option<Proposal>,
    last_slot: u64,
}

impl Vault {
    #[allow(clippy::too_many_arguments)]
    pub fn register(
        ctx: Context, keys: [FalconKey; 3], spend_key: XmssKey, guardian: XmssKey,
        allowed: Id, cap: u64, daily_limit: u64, delay: u64, falcon_pop: [&[u8]; 3],
        spend_pop: &[u8], guardian_pop: &[u8],
    ) -> Result<Self, Error> {
        if cap == 0 || daily_limit < cap || delay == 0 || spend_key == guardian ||
            keys[0] == keys[1] || keys[0] == keys[2] || keys[1] == keys[2] ||
            [ctx.genesis, ctx.program, ctx.vault, allowed].contains(&[0; 32]) {
            return Err(Error::InvalidConfig);
        }
        let challenge = |role| registration_digest(ctx, &keys, &spend_key, &guardian,
            &allowed, cap, daily_limit, delay, role);
        for (i, key) in keys.iter().enumerate() {
            if !verify_falcon(key, &challenge(i as u8), falcon_pop[i]) {
                return Err(Error::InvalidSignature);
            }
        }
        let mut spend_leaves = [0; 32];
        let mut guardian_leaves = [0; 32];
        consume(&mut spend_leaves, verify_xmss(&spend_key, &challenge(3), spend_pop)?)?;
        consume(&mut guardian_leaves, verify_xmss(&guardian, &challenge(4), guardian_pop)?)?;
        Ok(Self { ctx, keys, spend_key, guardian, allowed, cap, budget: DailyBudget::new(daily_limit).map_err(Error::DailyBudget)?, delay, nonce: 0,
            frozen: false, spend_leaves, guardian_leaves, proposal: None, last_slot: 0 })
    }

    pub fn nonce(&self) -> u64 { self.nonce }
    pub fn frozen(&self) -> bool { self.frozen }
    pub fn budget(&self) -> DailyBudget { self.budget }

    fn check_slot(&self, slot: u64) -> Result<(), Error> {
        if slot < self.last_slot { Err(Error::Replay) } else { Ok(()) }
    }

    fn spend_digest(&self, p: Proposal) -> Id {
        hash(&[b"CLAWD/PQBUNKER/SPEND/v2", &context_hash(self.ctx), &0u64.to_le_bytes(),
            &self.nonce.to_le_bytes(), &p.action.destination,
            &p.action.lamports.to_le_bytes(), &p.expiry.to_le_bytes()])
    }

    fn active(&self, slot: u64) -> Result<Proposal, Error> {
        self.check_slot(slot)?;
        if self.frozen { return Err(Error::Frozen); }
        let p = self.proposal.ok_or(Error::NotReady)?;
        if slot > p.expiry { return Err(Error::Expired); }
        Ok(p)
    }

    pub fn propose(&mut self, action: Spend, expiry: u64, slot: u64) -> Result<Id, Error> {
        self.check_slot(slot)?;
        if self.frozen { return Err(Error::Frozen); }
        if self.proposal.is_some() { return Err(Error::Pending); }
        if action.destination != self.allowed || action.lamports == 0 || action.lamports > self.cap {
            return Err(Error::InvalidAction);
        }
        if expiry < slot.checked_add(self.delay).ok_or(Error::Overflow)? {
            return Err(Error::Expired);
        }
        let p = Proposal { action, expiry, approvals: 0, hybrid: false, eta: None };
        self.proposal = Some(p);
        self.last_slot = slot;
        Ok(self.spend_digest(p))
    }

    /// Set ETA once, when BOTH legs first satisfy the policy.
    fn ready(&self, p: &mut Proposal, slot: u64) -> Result<(), Error> {
        if p.approvals.count_ones() >= 2 && p.hybrid && p.eta.is_none() {
            let eta = slot.checked_add(self.delay).ok_or(Error::Overflow)?;
            if eta > p.expiry { return Err(Error::Expired); }
            p.eta = Some(eta);
        }
        Ok(())
    }

    pub fn approve_falcon(&mut self, index: usize, signature: &[u8], slot: u64) -> Result<(), Error> {
        let mut p = self.active(slot)?;
        let key = self.keys.get(index).ok_or(Error::InvalidIndex)?;
        let bit = 1u8 << index;
        if p.approvals & bit != 0 { return Err(Error::Duplicate); }
        if !verify_falcon(key, &self.spend_digest(p), signature) { return Err(Error::InvalidSignature); }
        p.approvals |= bit;
        self.ready(&mut p, slot)?;
        self.proposal = Some(p);
        self.last_slot = slot;
        Ok(())
    }

    pub fn approve_xmss(&mut self, signature: &[u8], slot: u64) -> Result<(), Error> {
        let mut p = self.active(slot)?;
        if p.hybrid { return Err(Error::Duplicate); }
        let leaf = verify_xmss(&self.spend_key, &self.spend_digest(p), signature)?;
        let mut leaves = self.spend_leaves;
        consume(&mut leaves, leaf)?;
        p.hybrid = true;
        self.ready(&mut p, slot)?;
        self.spend_leaves = leaves;
        self.proposal = Some(p);
        self.last_slot = slot;
        Ok(())
    }

    /// Returns a simulated authorized intent; does not transfer anything.
    pub fn execute_model(&mut self, action: Spend, slot: u64, unix_timestamp: i64) -> Result<Spend, Error> {
        let p = self.active(slot)?;
        if p.action != action { return Err(Error::InvalidAction); }
        if p.approvals.count_ones() < 2 || !p.hybrid ||
            p.eta.map_or(true, |eta| slot < eta) { return Err(Error::NotReady); }
        let next = self.nonce.checked_add(1).ok_or(Error::Overflow)?;
        let budget = self.budget.debit(action.lamports, unix_timestamp).map_err(Error::DailyBudget)?;
        self.budget = budget;
        self.nonce = next;
        self.proposal = None;
        self.last_slot = slot;
        Ok(action)
    }

    /// Expired proposals consume a nonce; they cannot be reopened with old approvals.
    pub fn expire(&mut self, slot: u64) -> Result<(), Error> {
        self.check_slot(slot)?;
        let p = self.proposal.ok_or(Error::NotReady)?;
        if slot <= p.expiry { return Err(Error::NotReady); }
        self.nonce = self.nonce.checked_add(1).ok_or(Error::Overflow)?;
        self.proposal = None;
        self.last_slot = slot;
        Ok(())
    }

    pub fn freeze_digest(&self) -> Id {
        hash(&[b"CLAWD/PQBUNKER/FREEZE/v2", &context_hash(self.ctx),
            &self.nonce.to_le_bytes()])
    }

    /// Guardian can irreversibly freeze this model, never authorize a transfer.
    pub fn freeze(&mut self, signature: &[u8], slot: u64) -> Result<(), Error> {
        self.check_slot(slot)?;
        if self.frozen { return Err(Error::Frozen); }
        let leaf = verify_xmss(&self.guardian, &self.freeze_digest(), signature)?;
        consume(&mut self.guardian_leaves, leaf)?;
        self.frozen = true;
        self.proposal = None;
        self.last_slot = slot;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pqcrypto_falcon::falcon512;
    use pqcrypto_traits::sign::{PublicKey as _, DetachedSignature as _};

    // Test-only fixture bypasses registration to isolate state-machine checks.
    // Never used to test or claim actual cryptographic authorization.
    fn fixture() -> Vault {
        Vault { ctx: Context { genesis: [1;32], program: [2;32], vault: [3;32] },
            keys: [[0;897];3], spend_key: [0;41], guardian: [1;41], allowed: [4;32],
            cap: 100, budget: DailyBudget::new(150).unwrap(), delay: 10, nonce: 0, frozen: false, spend_leaves: [0;32],
            guardian_leaves: [0;32], proposal: None, last_slot: 0 }
    }

    fn action() -> Spend { Spend { destination: [4;32], lamports: 50 } }

    #[test]
    fn real_falcon_roundtrip_and_wrong_message() {
        let (pk, sk) = falcon512::keypair();
        let key: FalconKey = pk.as_bytes().try_into().unwrap();
        let message = [7;32];
        let sig = falcon512::detached_sign(&message, &sk);
        let mut wire = [0;666];
        assert!(sig.as_bytes().len() <= wire.len());
        wire[..sig.as_bytes().len()].copy_from_slice(sig.as_bytes());
        assert!(verify_falcon(&key, &message, &wire));
        assert!(!verify_falcon(&key, &[8;32], &wire));
        assert!(!verify_falcon(&key, &message, &wire[..10]));
    }

    #[test]
    fn rejects_duplicate_registration_keys() {
        let v = fixture();
        assert!(matches!(Vault::register(v.ctx, v.keys, v.spend_key, v.guardian,
            v.allowed, v.cap, v.budget.limit(), v.delay, [&[];3], &[], &[]), Err(Error::InvalidConfig)));
    }

    #[test]
    fn rejects_unverified_and_out_of_range_approvals() {
        let mut v = fixture();
        v.propose(action(), 100, 1).unwrap();
        assert_eq!(v.approve_falcon(3, &[], 2), Err(Error::InvalidIndex));
        assert_eq!(v.approve_falcon(0, &[], 2), Err(Error::InvalidSignature));
        assert_eq!(v.approve_xmss(&[], 2), Err(Error::InvalidSignature));
        assert_eq!(v.execute_model(action(), 99, 99), Err(Error::NotReady));
    }

    #[test]
    fn all_approval_bitmaps_need_hybrid_and_distinct_quorum() {
        for mask in 0u8..8 {
            for hybrid in [false,true] {
                let mut v = fixture();
                v.propose(action(), 100, 1).unwrap();
                let mut p = v.proposal.unwrap();
                p.approvals = mask;
                p.hybrid = hybrid;
                v.ready(&mut p, 2).unwrap();
                v.proposal = Some(p);
                assert_eq!(v.execute_model(action(), 11, 11), Err(Error::NotReady));
                let result = v.execute_model(action(), 12, 12);
                assert_eq!(result.is_ok(), mask.count_ones() >= 2 && hybrid);
            }
        }
    }

    #[test]
    fn rejects_action_mutation_and_reexecution() {
        let mut v = fixture();
        v.propose(action(), 100, 1).unwrap();
        let mut p = v.proposal.unwrap();
        p.approvals = 3; p.hybrid = true;
        v.ready(&mut p, 2).unwrap(); v.proposal = Some(p);
        assert_eq!(v.approve_falcon(0, &[], 3), Err(Error::Duplicate));
        assert_eq!(v.execute_model(Spend { lamports: 51, ..action() }, 12, 12), Err(Error::InvalidAction));
        assert_eq!(v.execute_model(action(), 12, 12), Ok(action()));
        assert_eq!(v.nonce(), 1);
        assert_eq!(v.execute_model(action(), 12, 12), Err(Error::NotReady));
    }

    #[test]
    fn cumulative_cap_rejects_without_state_mutation_then_rolls_over() {
        let mut v = fixture();
        let spend = Spend { destination: [4;32], lamports: 100 };
        let prepare = |v: &mut Vault, slot: u64| {
            v.propose(spend, slot + 100, slot).unwrap();
            let mut p = v.proposal.unwrap();
            p.approvals = 3; p.hybrid = true;
            v.ready(&mut p, slot).unwrap();
            v.proposal = Some(p);
        };
        prepare(&mut v,1);
        assert_eq!(v.execute_model(spend,11,86399),Ok(spend));
        assert_eq!(v.budget().spent(),100);
        prepare(&mut v,12);
        let snapshot = v.budget();
        assert_eq!(v.execute_model(spend,22,86399),Err(Error::DailyBudget(BudgetError::Limit)));
        assert_eq!(v.budget(),snapshot);
        assert_eq!(v.nonce(),1);
        assert_eq!(v.execute_model(spend,22,86400),Ok(spend));
        assert_eq!(v.budget().spent(),100);
        assert_eq!(v.nonce(),2);
    }

    #[test]
    fn expiry_advances_nonce_and_changes_digest() {
        let mut v = fixture();
        let old = v.propose(action(), 20, 1).unwrap();
        assert_eq!(v.expire(20), Err(Error::NotReady));
        v.expire(21).unwrap();
        let new = v.propose(action(), 40, 21).unwrap();
        assert_ne!(old, new);
        assert_eq!(v.nonce(), 1);
    }

    #[test]
    fn leaf_tracking_and_bounds() {
        let mut b = [0;32];
        for leaf in 0..256 { consume(&mut b, leaf).unwrap(); }
        assert_eq!(b, [255;32]);
        assert_eq!(consume(&mut b, 255), Err(Error::Replay));
        assert_eq!(consume(&mut b, 256), Err(Error::InvalidSignature));
    }

    #[test]
    fn frozen_and_cap_reject() {
        let mut v = fixture();
        assert_eq!(v.propose(Spend { lamports: 101, ..action() }, 100, 1), Err(Error::InvalidAction));
        v.frozen = true;
        assert_eq!(v.propose(action(), 100, 1), Err(Error::Frozen));
    }
}

#[cfg(test)]
mod hybrid_integration {
    use super::*;
    use pqcrypto_falcon::falcon512;
    use pqcrypto_traits::sign::{PublicKey as _, DetachedSignature as _};
    use solana_xmss::SigningKey;

    fn sign(sk: &falcon512::SecretKey, digest: &Id) -> [u8;666] {
        let sig = falcon512::detached_sign(digest, sk);
        let mut wire = [0;666];
        wire[..sig.as_bytes().len()].copy_from_slice(sig.as_bytes());
        wire
    }

    #[test]
    fn genuine_hybrid_registration_spend_and_freeze() {
        let tmp = tempfile::tempdir().unwrap();
        let mut xmss = SigningKey::create(tmp.path().join("spend.key")).unwrap();
        let mut guard = SigningKey::create(tmp.path().join("guardian.key")).unwrap();
        let spend_key = xmss.verifying_key().to_bytes();
        let guardian = guard.verifying_key().to_bytes();
        let pairs = [falcon512::keypair(), falcon512::keypair(), falcon512::keypair()];
        let keys: [FalconKey;3] = std::array::from_fn(|i| pairs[i].0.as_bytes().try_into().unwrap());
        let ctx = Context { genesis: [1;32], program: [2;32], vault: [3;32] };
        let allowed = [4;32];
        let challenge = |role| registration_digest(ctx,&keys,&spend_key,&guardian,&allowed,100,150,10,role);
        let pops: [[u8;666];3] = std::array::from_fn(|i| sign(&pairs[i].1,&challenge(i as u8)));
        let pop = xmss.sign(&challenge(3)).unwrap();
        let gpop = guard.sign(&challenge(4)).unwrap();
        let mut v = Vault::register(ctx, keys, spend_key, guardian, allowed, 100, 150, 10,
            [&pops[0],&pops[1],&pops[2]], pop.as_bytes(), gpop.as_bytes()).unwrap();
        let action = Spend { destination: allowed, lamports: 50 };
        let digest = v.propose(action,100,1).unwrap();
        let f0 = sign(&pairs[0].1,&digest);
        let f1 = sign(&pairs[1].1,&digest);
        v.approve_falcon(0,&f0,2).unwrap();
        assert_eq!(v.approve_falcon(1,&f0,2),Err(Error::InvalidSignature));
        v.approve_falcon(1,&f1,3).unwrap();
        assert_eq!(v.execute_model(action, 20, 20),Err(Error::NotReady));
        let xsig = xmss.sign(&digest).unwrap();
        v.approve_xmss(xsig.as_bytes(),20).unwrap();
        assert_eq!(v.execute_model(action, 29, 29),Err(Error::NotReady));
        assert_eq!(v.execute_model(action, 30, 30),Ok(action));
        let new_digest = v.propose(action,120,31).unwrap();
        assert_ne!(digest,new_digest);
        assert_eq!(v.approve_falcon(0,&f0,32),Err(Error::InvalidSignature));
        assert_eq!(v.approve_xmss(xsig.as_bytes(),32),Err(Error::InvalidSignature));
        let freeze = guard.sign(&v.freeze_digest()).unwrap();
        v.freeze(freeze.as_bytes(),33).unwrap();
        assert_eq!(v.execute_model(action, 100, 100),Err(Error::Frozen));
    }
}
