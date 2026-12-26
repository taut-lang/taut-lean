#!/usr/bin/env bash
# scripts/gen_prelude_tolean.sh
# Deterministic build-time generator for `lean_front/prelude_pre/{lin,bv}.tolean`.
#
# Generated `.tolean` files are intentionally gitignored (never committed to Git).
# Stage 1 compiles `cli/main.taut` with the configured backend/opt (warming the incremental
# object cache) and emits SHA-256-sealed, 0-axiom kernel-checked `lin.tolean` & `bv.tolean`
# in ~0.6s. Passing `--build <out_bin>` immediately links the final standalone binary
# (reusing ~124/126 cached object files) and verifies embedded `.rodata` replay via
# `<out_bin> emit-prelude-cache --check`.
#
# Usage:
#   ./scripts/gen_prelude_tolean.sh
#   ./scripts/gen_prelude_tolean.sh --build build/taut-lean
#   ./scripts/gen_prelude_tolean.sh --reuse-existing --build build/taut-lean
#   TAUT_BACKEND=llvm TAUT_OPT=O3 ./scripts/gen_prelude_tolean.sh --build build/taut-lean

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT_DIR"

TAUT_BIN="${TAUT_BIN:-taut}"
TAUT_BACKEND="${TAUT_BACKEND:-kova}"
TAUT_OPT="${TAUT_OPT:-O3}"
OUT_DIR="lean_front/prelude_pre"
BUILD_OUT=""
REUSE_EXISTING=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --build)
      if [ "$#" -lt 2 ]; then
        echo "error: --build requires an output binary path" >&2
        exit 2
      fi
      BUILD_OUT="$2"
      shift 2
      ;;
    --out-dir)
      if [ "$#" -lt 2 ]; then
        echo "error: --out-dir requires a directory path" >&2
        exit 2
      fi
      OUT_DIR="$2"
      shift 2
      ;;
    --reuse-existing)
      REUSE_EXISTING=1
      shift
      ;;
    -h|--help)
      sed -n '2,16p' "$0"
      exit 0
      ;;
    *)
      echo "error: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

EXE_SUFFIX=""
case "$(uname -s 2>/dev/null || echo "")" in
  MINGW*|MSYS*|CYGWIN*) EXE_SUFFIX=".exe" ;;
esac

mkdir -p build "$OUT_DIR"
GEN_BIN="build/taut-lean-prelude-gen${EXE_SUFFIX}"

if [ "$REUSE_EXISTING" -eq 1 ] && [ -n "$BUILD_OUT" ] && [ -s "${OUT_DIR}/lin.tolean" ] && [ -s "${OUT_DIR}/bv.tolean" ]; then
  mkdir -p "$(dirname "$BUILD_OUT")"
  "$TAUT_BIN" build --backend "$TAUT_BACKEND" --opt "$TAUT_OPT" cli/main.taut -o "$BUILD_OUT"
  if "$BUILD_OUT" emit-prelude-cache --check; then
    exit 0
  fi
  echo "info: cached ${OUT_DIR}/{lin,bv}.tolean failed --check; regenerating cleanly from source using freshly built CLI..." >&2
  rm -f "${OUT_DIR}/lin.tolean" "${OUT_DIR}/bv.tolean"
  # `emit-prelude-cache` elaborates strictly from canonical embedded `.lean` sources and is
  # independent of `PRELUDE_PRE_ASSETS`, so reuse `$BUILD_OUT` directly instead of compiling a
  # redundant third binary (`$GEN_BIN`).
  "$BUILD_OUT" emit-prelude-cache "$OUT_DIR"
  if [ ! -s "${OUT_DIR}/lin.tolean" ] || [ ! -s "${OUT_DIR}/bv.tolean" ]; then
    echo "error: expected non-empty ${OUT_DIR}/lin.tolean and ${OUT_DIR}/bv.tolean" >&2
    exit 1
  fi
  "$TAUT_BIN" build --backend "$TAUT_BACKEND" --opt "$TAUT_OPT" cli/main.taut -o "$BUILD_OUT"
  "$BUILD_OUT" emit-prelude-cache --check
  exit 0
fi

"$TAUT_BIN" build --backend "$TAUT_BACKEND" --opt "$TAUT_OPT" cli/main.taut -o "$GEN_BIN"
"$GEN_BIN" emit-prelude-cache "$OUT_DIR"

if [ ! -s "${OUT_DIR}/lin.tolean" ] || [ ! -s "${OUT_DIR}/bv.tolean" ]; then
  echo "error: expected non-empty ${OUT_DIR}/lin.tolean and ${OUT_DIR}/bv.tolean" >&2
  exit 1
fi

if [ -n "$BUILD_OUT" ]; then
  mkdir -p "$(dirname "$BUILD_OUT")"
  "$TAUT_BIN" build --backend "$TAUT_BACKEND" --opt "$TAUT_OPT" cli/main.taut -o "$BUILD_OUT"
  "$BUILD_OUT" emit-prelude-cache --check
fi
