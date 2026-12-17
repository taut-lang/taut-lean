#!/usr/bin/env bash
# Run with a path to the workspace containing keel/ and a fresh output directory.
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export PATH="$(lean --print-prefix)/bin:$PATH"
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$1" && pwd)"
mkdir -p "$2"
out="$(cd "$2" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
z3 "$here/Compare.smt2" | tee "$out/z3.log"
z3 "$here/Adequacy.smt2" | tee "$out/adequacy.log"
git -C "$root/keel" archive efdc985a5d906713a8bfc667e9be71f0b53a7011 proofs/lean4 | tar -x -C "$work"
cd "$work/proofs/lean4"
for module in RingNative RingAgreement; do
  cp "$here/$module.lean.txt" "$module.lean"
done
lake build > "$out/build.log" 2>&1
lake env lean -o RingNative.olean RingNative.lean | tee "$out/RingNative.log"
lake env lean -o RingAgreement.olean RingAgreement.lean | tee "$out/RingAgreement.log"
export LEAN_PATH="$PWD:$PWD/.lake/build/lib/lean"
leanexport RingAgreement -- RingAgreement.bitvector_claim RingAgreement.specification_matches_export RingAgreement.wrap32_correct RingAgreement.wrong_width > set.ndjson
leanchecker --from-export set.ndjson
lean4lean --import set.ndjson
con-leche set.ndjson
python3 - "$out" "$here" <<'PY'
import json, pathlib, sys, hashlib
out, here = map(pathlib.Path, sys.argv[1:])
for file, expected in [('z3.log',['unsat','sat']),('adequacy.log',['sat','unsat','sat','unsat','unsat','sat','unsat'])]:
    result=[s for s in (out/file).read_text().splitlines() if s in ['sat','unsat','unknown']]
    if result != expected: raise SystemExit(f'{file}: {result}')
if '_native.bv_decide' not in (out/'RingNative.log').read_text() or '_native.' in (out/'RingAgreement.log').read_text():
    raise SystemExit('Please review the axiom policy')
digest=hashlib.sha256(pathlib.Path("set.ndjson").read_bytes()).hexdigest()
reference=json.loads((here/'replay.json').read_text())['sha256']
print('Export digest:',digest,'same as reference:',reference==digest)
PY
