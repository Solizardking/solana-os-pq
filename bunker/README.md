# CLAWD PQ BUNKER — research v0.1

**Host authorization model only. Not an SVM program, audited vault, or custody product. Do not fund.**
This isolated crate introduces a fixed 2-of-3 compressed Falcon-512 quorum AND a separate
DKKW25 generalized XMSS key for every spend. A different XMSS key can only freeze.
It uses real verifier library calls; the state machine does not sign or submit transactions.
The model uses a single allowed recipient, per-intent cap, and slot-based delay. It is permanently
in bunker mode; no unfreeze, rotation, recovery, token or native transfer is implemented.
No wallet, registry, mainnet, or existing proof claim is changed.

## Scope and decisions

- PQSB reference: Solizardking/PQSB @ 4fac166eaac22ac97fdf49d3242f35451c57f1d9.
  Bitcoin-specific construction is not transplanted or asserted equivalent to this model.
- Wallet reference: Solizardking/clawd-wallet docs/PQ_FOUNDATION.md and foundation-lock.json;
  the experimental activation gates remain false.
- Native PQ registry: this repo anchors commitments, not authorization. No registry write or
  assumption about an Ed25519 registration authority; future binding must be separately validated.
- Falcon: solana-falcon512 0.2.1, SHAKE256 compressed 0x39, 897-byte raw key.
  Existing fn-dsa 0.4 keys/signatures are not assumed compatible; no header conversion or fallback.
  Raw verification is intentionally used first; prepared-key optimization must bind canonical raw keys.
- Hash leg: solana-xmss 0.1.0 (DKKW25 generalized XMSS, NOT RFC 8391), 41-byte public key,
  1037-byte signature, 256 leaves. Separate per-key bitmaps persist across model proposals.
  Off-chain signer must maintain non-rollbackable state even when a submission fails.
- Proof-of-possession binds all initial keys, roles, cluster/program/vault, cap and delay.
  Distinct Falcon key encodings and separate hash-key roles are mandatory.
- Fixed-length, domain-separated SHA-256 message fields, little-endian u64. Epoch fixed at zero
  pending rotation. Spend and guardian signatures have different domains.
- All clock inputs are model inputs, not trusted chain clock; caller must not use this as enforcement.
  No persistent store: restarting or re-instantiating the model is not safe for real signers.
- Proposal creation is untrusted in the model; on-chain implementation must address proposal
  griefing and require authenticated creation or bounded per-proposer resources.
- Slot delays and a per-intent cap are not a daily cap. Daily limit and audited allowlist
  policy must be added before native custody. No recovery, rotation, guardian cancellation,
  bunker disengage or normal mode in this slice.
- Key generation occurs only in an ephemeral Falcon test. No production signing or wallet creation.

## Tests (not run at authoring)

    cargo test --manifest-path bunker/Cargo.toml

The unit suite includes an actual PQClean Falcon positive/negative roundtrip and policy checks
with internal test fixtures. Fixture-injected approval bits are not cryptographic evidence.
Positive XMSS end-to-end, registration, cross-cluster and independent fixed vectors, differential
fuzzing, dependency lock/review, and all SBF benchmarks remain required.

## Release gates

1. Run host tests, resolve dependency lock, review licenses and independent Falcon/XMSS wire vectors.
2. Add proof-of-possession and signed positive hybrid integration tests with fresh test-only keys.
3. Implement separate native Solana program and exact PDA/account ownership, atomic CPI and
   trusted Clock handling. Test on LiteSVM with 1-signature staged transactions first.
4. Add nonce/epoch, rotation/recovery design, daily limits, authorization-bound proposal creation,
   persistent global key uniqueness/leaf lifecycle, and freeze-only guardian policy. Never reset
   XMSS state under the same key. Program upgrade trust must be explicitly reviewed.
5. Measure actual serialized legacy/v1 transaction bytes and CU; publisher numbers are not
   measurements of this vault. Resolve SBF stack and malformed input behavior.
6. AXIOM/Lean and Aristotle: P1 verifier totality; P2 distinct valid threshold + hybrid;
   P3 nonce/epoch; P4 duplicates; P5 action equality; P6 delay; P7 rotation;
   P8 fee payer has no authority; P9 actual outflow/limits; P10 guardian confinement.
   No theorem or proof is claimed here. No private AXIOM code or credentials imported.
7. Independent audit, reproducible deployed binary, signed HADES Witness receipts, finalized
   readback. Only then consider separate consented devnet test deployment, followed by a new
   review and explicit mainnet authorization.

Upstream APIs: https://docs.rs/solana-falcon512/0.2.1/solana_falcon512/ and
https://docs.rs/solana-xmss/0.1.0/solana_xmss/. Both unaudited. Do not claim quantum-proof security.
