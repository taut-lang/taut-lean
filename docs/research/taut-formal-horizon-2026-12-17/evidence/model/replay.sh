#!/usr/bin/env bash
# Use the same Taut source snapshot and CLI as the native verification suite.
set -euo pipefail
src="$(cd "$1" && pwd)"
taut_bin="${TAUT_BIN:-$src/target/debug/taut}"
test -x "$taut_bin"
mkdir -p "$2"
out="$(cd "$2" && pwd)"
cd "$src"
work="$(mktemp -d "$src/export-control.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
cp benchmarks/verification/standards/std11_raft_split_brain_unsafe.taut "$work/original.taut"
cd "$work"
python3 - <<'PY'
import pathlib
orig=pathlib.Path("original.taut").read_text()
old="V1ChangeVoteN1 => if self.v1 == 1 {"
assert orig.count(old)==1
pathlib.Path("control.taut").write_text(orig.replace(old,old.replace("== 1","== 0")))
PY
diff -u original.taut control.taut > "$out/guard.diff" || test "$?" -eq 1
for name in original control; do
    mkdir -p "$out/$name"
    ret=0
    "$taut_bin" modelcheck "$name.taut" --no-cache --export-tla "$out/$name" --export-quint "$out/$name" > "$out/$name/result.log" 2>&1 || ret=$?
    head -n 5 "$out/$name/result.log"
    if test "$name" = original; then
        test "$ret" = 1
        grep -q CounterexampleFound "$out/$name/result.log"
    else
        test "$ret" = 0
        grep -q ExhaustiveInModel "$out/$name/result.log"
    fi
done
cd "$out"
for ext in qnt scope.json tla cfg; do
    cmp "original/BadRaftState.$ext" "control/BadRaftState.$ext"
    shasum -a 256 "original/BadRaftState.$ext" "control/BadRaftState.$ext"
done
