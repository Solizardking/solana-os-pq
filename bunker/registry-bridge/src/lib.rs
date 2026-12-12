//! Host enrollment evidence only; no spending authority, RPC or registry writes.
//! The caller must independently authenticate finalized observations and cluster identity.
#![forbid(unsafe_code)]
use clawd_pq_key_registry_interface::{state::RegistryRecord, verify_inclusion,
    InclusionProof, PqPublicKey, SchemeId, RECORD_SEED};
use sha2::{Digest, Sha256};
use solana_address::Address;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Network { SolanaDevnet, ClawdChain }
impl Network {
    pub fn registry(self) -> Address {
        match self {
            Self::SolanaDevnet => Address::from_str_const("42u3sULmoTU9FTL26CXeXnDGEHevNy6sqmVQCE4VDDFj"),
            Self::ClawdChain => Address::from_str_const("ArWFpGyeMPSno5dVwcYoHoCuSR2qA8RMHn845AADPWvD"),
        }
    }
}
#[derive(Debug, PartialEq, Eq)]
pub enum Error { Genesis, Owner, Address, Record, Authority, Scheme, Commitment, Slot, Signature, Challenge }
pub struct Observation<'a> {
    pub genesis: [u8;32], pub owner: Address, pub address: Address,
    pub slot: u64, pub lamports: u64, pub data: &'a [u8],
}
#[derive(Debug, PartialEq, Eq)]
pub struct Enrollment {
    pub genesis: [u8;32], pub registry: Address, pub record: Address,
    pub authority: Address, pub commitment: [u8;32], pub public_key: Vec<u8>,
    pub updated_slot: u64, pub observed_slot: u64,
}
/// Bind fresh challenge to the intended bunker and registry snapshot.
pub fn challenge_digest(genesis: &[u8;32], registry: &Address, authority: &Address,
    record: &Address, commitment: &[u8;32], bunker: &[u8;32], nonce: &[u8;32]) -> [u8;32] {
    let mut h = Sha256::new();
    h.update(b"CLAWD/PQBUNKER/REGISTRY-ENROLL/v1");
    for part in [genesis.as_slice(),registry.as_ref(),authority.as_ref(),record.as_ref(),
        commitment.as_slice(),bunker.as_slice(),nonce.as_slice()] { h.update(part); }
    h.finalize().into()
}
/// Returns a checked observation, never a spend approval or a compressed Falcon key.
/// Nonce generation/consumption and finalized RPC verification remain caller obligations.
pub fn verify_enrollment(network: Network, expected_genesis: [u8;32], authority: Address,
    observed: Observation<'_>, key: &PqPublicKey, proof: &InclusionProof,
    bunker: &[u8;32], nonce: &[u8;32], signature: &[u8]) -> Result<Enrollment,Error> {
    if expected_genesis == [0;32] || observed.genesis != expected_genesis { return Err(Error::Genesis); }
    if *bunker == [0;32] || *nonce == [0;32] { return Err(Error::Challenge); }
    let registry = network.registry();
    if observed.owner != registry { return Err(Error::Owner); }
    let (record_address, _) = Address::find_program_address(&[RECORD_SEED, authority.as_ref()], &registry);
    if observed.address != record_address { return Err(Error::Address); }
    let record = RegistryRecord::unpack(observed.data).map_err(|_| Error::Record)?;
    if record.authority != authority.to_bytes() { return Err(Error::Authority); }
    if record.registered_slot > record.updated_slot || record.updated_slot > observed.slot { return Err(Error::Slot); }
    if observed.lamports < record.deposit_lamports { return Err(Error::Record); }
    if key.scheme != SchemeId::FN_DSA_512 || record.schemes.len() != proof.key_count as usize ||
        record.schemes.get(proof.index as usize) != Some(&key.scheme) { return Err(Error::Scheme); }
    if !verify_inclusion(&record.authority,&record.commitment,key,proof) { return Err(Error::Commitment); }
    let challenge = challenge_digest(&expected_genesis,&registry,&authority,&record_address,&record.commitment,bunker,nonce);
    clawd_pq_signatures::verify(key.scheme,&key.key,&challenge,signature).map_err(|_| Error::Signature)?;
    Ok(Enrollment { genesis: observed.genesis, registry, record: observed.address,
        authority, commitment: record.commitment, public_key: key.key.clone(),
        updated_slot: record.updated_slot, observed_slot: observed.slot })
}
#[cfg(test)]
mod tests {
    use super::*;
    use clawd_pq_key_registry_interface::{authority_commitment,commitment::inclusion_proof};
    use clawd_pq_signatures::{PqKeypair,PqSigner};
    #[test]
    fn actual_registry_wire_and_fn_dsa_signature() {
        let network = Network::SolanaDevnet;
        let authority = Address::new_from_array([9;32]);
        let registry = network.registry();
        let record_address = Address::find_program_address(&[RECORD_SEED,authority.as_ref()],&registry).0;
        // Public deterministic test seed; not a real wallet.
        let signer = PqKeypair::derive(&[42;32],SchemeId::FN_DSA_512,0).unwrap();
        let key = signer.registry_key();
        let keys = vec![key.clone()];
        let proof = inclusion_proof(&keys,0).unwrap();
        let record = RegistryRecord { authority: authority.to_bytes(),
            commitment: authority_commitment(&authority.to_bytes(),&keys).unwrap(),
            schemes: vec![key.scheme], deposit_lamports: 100, registered_slot: 10, updated_slot: 11 };
        let bytes = record.pack().unwrap();
        let observation = || Observation { genesis:[1;32],owner:registry,address:record_address,
            slot:12,lamports:100,data:&bytes };
        let sig = signer.sign_deterministic(&challenge_digest(&[1;32],&registry,&authority,
            &record_address,&record.commitment,&[7;32],&[8;32])).unwrap();
        let check = |obs, key: &PqPublicKey, genesis, nonce| verify_enrollment(network,genesis,
            authority,obs,key,&proof,&[7;32],&nonce,&sig);
        assert!(check(observation(),&key,[1;32],[8;32]).is_ok());
        assert_eq!(check(observation(),&key,[2;32],[8;32]),Err(Error::Genesis));
        let mut bad = observation(); bad.owner = Network::ClawdChain.registry();
        assert_eq!(check(bad,&key,[1;32],[8;32]),Err(Error::Owner));
        let mut bad = observation(); bad.address = Address::new_from_array([2;32]);
        assert_eq!(check(bad,&key,[1;32],[8;32]),Err(Error::Address));
        let mut bad = observation(); bad.slot = 10;
        assert_eq!(check(bad,&key,[1;32],[8;32]),Err(Error::Slot));
        let mut other = key.clone(); other.key[10] ^= 1;
        assert_eq!(check(observation(),&other,[1;32],[8;32]),Err(Error::Commitment));
        assert_eq!(check(observation(),&key,[1;32],[9;32]),Err(Error::Signature));
        let mut other = key.clone(); other.scheme = SchemeId::XMSS_RESERVED;
        assert_eq!(check(observation(),&other,[1;32],[8;32]),Err(Error::Scheme));
    }
}
