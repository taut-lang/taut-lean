#!/usr/bin/env bash
# First argument points to a clean source snapshot, second to the results directory.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$2"
out="$(cd "$2" && pwd)"
cd "$1"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
export TAUT_BIN="$CARGO_TARGET_DIR/debug/taut"
rustc --version
z3 --version
cargo build --offline --locked -p taut-cli --no-default-features
test -x "$TAUT_BIN"
cargo test --offline --locked -p taut-verify --test formal_phase_a_s1 --test formal_s2_s3_power_speed
work="$(mktemp -d "$PWD/taut-horizon.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$here/policies.taut.txt" policies.taut
"$TAUT_BIN" check policies.taut --spec-mutate | tee "$out/mutate.log"
"$TAUT_BIN" check policies.taut --autoharness | tee "$out/harness.log"
"$TAUT_BIN" check policies.taut --trust-report --trust-report-json "$out/trust.json" | tee "$out/trust.log"
cat policies.taut "$here/intent.taut.txt" > clients.taut
if "$TAUT_BIN" check clients.taut > "$out/client.log" 2>&1; then
   echo "Expected the independent client condition to refute the wrong contract"
   exit 1
fi
cat "$out/client.log"
grep -F 'error[V1004]' "$out/client.log" | grep 'check_wrong_origin'
test "$(grep -c 'error\[' "$out/client.log")" -eq 1
grep -F '[STRONG] next_wrong: 2/2' "$out/mutate.log"
grep -F '[STRONG] next_exact: 2/2' "$out/mutate.log"
