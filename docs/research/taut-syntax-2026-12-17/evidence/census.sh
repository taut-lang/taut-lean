#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$1"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/taut/target}"
mkdir -p taut/crates/taut-syntax/examples
cp "$here/census.rs" taut/crates/taut-syntax/examples/census.rs
(cd taut && cargo build --offline --locked -p taut-syntax --example census)
find taut/std taut/packages taut/apps keel kova p9ir gantry carve pivot wasmvm taut-kit -type f -name '*.taut' | grep -Ev '(^|/)([Tt]ests?|examples?|fixtures?|testdata|benchmarks?|demos?|target|\.taut|\.build|vendor|third_party|[a-z_]*_tests)(/|$)|(_tests?|_bench|_example)\.taut$' | LC_ALL=C sort > "$2/files.txt"
"$CARGO_TARGET_DIR/debug/examples/census" < "$2/files.txt" > "$2/ast.tsv" 2> "$2/parse-errors.log"
