#!/usr/bin/env bash
set -euo pipefail
cd "$1"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
export TAUT_BIN="$CARGO_TARGET_DIR/debug/taut"
cargo build --offline --locked -p taut-cli --no-default-features
cargo test --offline --locked --no-fail-fast -p taut-verify --test d72_linear_gate_tests --test ergonomics_l2a --test ergonomics_l2b --test formal_phase_a_s1 --test formal_s2_s3_power_speed --test gate1_d08_linear_await_w0451 --test spec_audit_e2e --test type_default_distinct_alias --test verify_dx_ergonomics_tests
