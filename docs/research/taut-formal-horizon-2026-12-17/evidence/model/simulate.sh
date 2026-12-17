#!/usr/bin/env bash
# Supply an output directory with original/ and control/ from replay.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$1"
if test "$here" != "$PWD"; then cp "$here/Election.qnt" .; fi
quint --version
for n in original control; do
    echo "Exported model $n"
    input="$n/BadRaftState.qnt"
    quint typecheck "$input"
    quint run "$input" --backend=typescript --seed=42 --max-samples=100 --max-steps=12 --invariant=safety_inv --out-itf="$n/trace.itf.json"
    quint run "$input" --backend=typescript --seed=42 --max-samples=100 --max-steps=12 --invariant='not(l0 and l1)'
done
quint typecheck Election.qnt
for name in original control; do
    ret=0
    quint run Election.qnt --backend=typescript --seed=42 --max-samples=100 --max-steps=12 --invariant=safety_inv --step="$name" --out-itf="$name/election.itf.json" > "$name/election.log" 2>&1 || ret=$?
    echo "Hand model $name exit $ret"
    tail -8 "$name/election.log"
    if test "$name" = original; then
        test "$ret" -eq 1
        grep -q 'Invariant violated' "$name/election.log"
    else
        test "$ret" -eq 0
        grep -q 'No violation found' "$name/election.log"
    fi
done
