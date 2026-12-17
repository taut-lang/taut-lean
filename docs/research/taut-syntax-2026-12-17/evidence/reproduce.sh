#!/usr/bin/env bash
# Usage: bash reproduce.sh /path/to/workspace  (git snapshots only, no workspace edits)
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$1" && pwd)"
work="$(mktemp -d)"
out="$work/results"
mkdir -p "$out"
echo "$work"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export PATH="$(lean --print-prefix)/bin:$PATH"
export CARGO_TARGET_DIR="$work/target"
while read -r repo commit; do
  mkdir -p "$work/ws/$repo"
  git -C "$root/$repo" archive "$commit" | tar -xf - -C "$work/ws/$repo"
done < "$here/snapshots.txt"
taut="$work/ws/taut"
exe="$CARGO_TARGET_DIR/debug/taut"
bash "$here/test.sh" "$taut" > "$out/tests.log" 2>&1
bash "$here/census.sh" "$work/ws" "$out"
python3 "$here/summarize.py" "$out"
python3 "$here/probes.py" "$out/cases"
mkdir "$work/reference"
for file in "$here"/cases/*.taut.txt; do
  cp "$file" "$work/reference/$(basename "$file" .txt)"
done
diff -qr "$out/cases" "$work/reference"
python3 "$here/run.py" "$exe" "$out/logs" "$taut"
python3 "$here/execute.py" "$exe" "$out/mir" "$taut" > "$out/mir.tsv"
python3 "$here/kit.py" "$exe" "$work/ws/taut-kit" "$out/kit" > "$out/kit.tsv"
python3 "$here/compare_lean.py" "$exe" "$out/lean" "$taut"
python3 "$here/bridges.py" "$out"
python3 "$here/validate.py" "$out"
echo "Results in $out"
