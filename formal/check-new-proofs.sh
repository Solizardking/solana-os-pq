#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake exe conformance ../vectors/pq-key-registry-v1.json
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean CheckNewProofs.lean | tee "$log"
python3 - "$log" <<'PY'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
names = ['leBytes_succ', 'readLe_leBytes', 'readLe_lt', 'slice_length', 'readLe_slice_lt', 'decode_wf']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in names:
    pattern = r"'PqRegistry\." + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    matches = list(re.finditer(pattern, s))
    if len(matches) != 1:
        raise SystemExit(f'Missing or ambiguous axiom result: {name}')
    axioms = {x.strip() for x in (matches[0].group(1) or '').split(',') if x.strip()}
    if axioms - allowed:
        raise SystemExit(f'{name}: unexpected axioms {axioms - allowed}')
print('All six selected theorem axiom sets are within the allowlist.')
PY
