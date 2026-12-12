# PQ Bunker v0.2 integration gates

Research only; no deployment, registry writes, live keys, or funds. The host
model passed PR #5 CI; this revision's new tests are pending.

## Registry and native verifier

The existing v1 registry commits keys per authority, one per scheme, with
Ed25519-controlled Replace/Remove. Keep enrollment evidence separate from
custody; registry changes must never override vault-pinned keys. The bridge
checks cluster identity supplied by a trusted caller, cluster-specific
program owner, record PDA, canonical bytes, key inclusion, and actual FN-DSA
challenge signature. No claim of live RPC authentication. The bridge's FN-DSA
key cannot be silently used as a compressed Falcon key; XMSS is reserved in
v1 and DKKW25 is not RFC 8391. No deployed scheme IDs changed.

The SBF probe only verifies read-only key/signature fixtures. It has no
transfer, registration, account creation, or authority. Run the host tests:

    cargo test --manifest-path bunker/Cargo.toml
    cargo test --manifest-path bunker/registry-bridge/Cargo.toml

On a reviewed Agave + Rust worker with the same runtime as the target,
build fresh and run LiteSVM:

    cargo build-sbf --manifest-path bunker/sbf-probe/Cargo.toml --arch v3
    BUNKER_PROBE_SO="$PWD/bunker/sbf-probe/target/deploy/clawd_pq_bunker_sbf_probe.so" cargo test --manifest-path bunker/sbf-probe/Cargo.toml --test litesvm -- --nocapture

Adjust the path to the actual build output. Record toolchain, binary SHA256,
compute consumed and positive/negative outcomes. Probe uses fixture accounts
instead of actual staged uploads; no transaction-fit or native custody claim.

## Rotation and recovery design (not implemented)

Require current hybrid quorum plus longer delay, new-key possession proofs,
epoch and nonce advancement, no in-place key substitution, and persistent
XMSS leaf state across all roles and rotations. Freeze-only guardian never
authorizes outflow or unilateral replacement. Recovery must have a separately
reviewed independent quorum, explicit recovery delay, and cancel policy;
until implemented, freeze is irreversible. Daily limit requires trusted
chain time, checked arithmetic, preserved accounting across policy changes,
and atomic settlement. Define UTC-day boundary and handle clock regression.

## Lean/Aristotle

Run from a reviewed Lean toolchain: lean bunker/formal/Bunker.lean.
The abstract predicate is a first specification, not an implementation proof.
Check axioms and correspondence separately. No hosted Aristotle run submitted.
P1 totality, P2 distinct verified signers, P3 nonce/epoch, P4 duplicate,
P5 action equality, P6 time, P7 rotation, P8 fee payer separation,
P9 atomic outflow and P10 guardian confinement remain release obligations.

## AXIOM / ZEUS / HADES and devnet gates

AXIOM checks source, theorem scope, axioms, toolchain, and artifact digest.
ZEUS only coordinates unsigned intents and human-approved offline signatures.
HADES consumes authenticated Witness evidence with explicit provenance and
scope; a receipt never authorizes a spend. These integrations are not enabled.
Before test-only devnet rehearsal: build native custody state machine, run
full SBF integration and negative tests, verify cluster genesis/program ID,
review upgrade authority, and approve a disposable test-only deployment.
Mainnet and independent audit are separate release gates; no self-review
counts as an independent audit.
