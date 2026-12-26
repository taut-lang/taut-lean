#!/usr/bin/env bash
# Self-contained build script for `taut-lean`.
#
# Uses `taut`, `kova`, and `z3` from PATH when already installed; otherwise
# fetches pinned, SHA-256-verified release archives into a temporary `.toolchain`
# directory, compiles `build/taut-lean` (`--backend kova --opt O3`), and cleans up.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

OUT="${1:-build/taut-lean}"
mkdir -p "$(dirname "$OUT")"

# Fast path: use preinstalled toolchain if `taut`, `kova`, and `z3` are available.
if command -v taut >/dev/null 2>&1 \
  && command -v kova >/dev/null 2>&1 \
  && command -v z3 >/dev/null 2>&1 \
  && taut --version >/dev/null 2>&1; then
  taut build --backend kova --opt O3 cli/main.taut -o "$OUT"
  "$OUT" --help >/dev/null
  exit 0
fi

TAUT_VER="v0.8.0"
KOVA_VER="v1.4.0"
Z3_VER="4.13.4"

OS="$(uname -s)"
ARCH="$(uname -m)"
case "${OS}:${ARCH}" in
  Linux:x86_64)
    TAUT_ARCHIVE="taut-${TAUT_VER}-x86_64-unknown-linux-gnu.tar.gz"
    TAUT_SHA="4deaad4f4ade338a5d77393b6798e339063cd21964bdc97d926d6cc718da051b"
    KOVA_ARCHIVE="kova-${KOVA_VER}-x86_64-unknown-linux-gnu.tar.gz"
    KOVA_SHA="b0a845569ebf79c396e69ed32a9b46dbdf3759a6557d23849e8f304b1ec22b47"
    Z3_ARCHIVE="z3-${Z3_VER}-x64-glibc-2.35.zip"
    Z3_SHA="93f91f9c6f4a00a041c19fc7a74adc1f441c8244ce70d486e19abcd89c6a014b"
    ;;
  Linux:aarch64|Linux:arm64)
    TAUT_ARCHIVE="taut-${TAUT_VER}-aarch64-unknown-linux-gnu.tar.gz"
    TAUT_SHA="5b999fb35ef88a92de4d36dc69775364ab0c68e14f08ba4737d94bb8f2b4d8ff"
    KOVA_ARCHIVE="kova-${KOVA_VER}-aarch64-unknown-linux-gnu.tar.gz"
    KOVA_SHA="811f77d4ff93650aba308f795c8f4e0f56fc3c3b5c4f4ba4b57df7baf1a240d4"
    Z3_ARCHIVE=""
    Z3_SHA=""
    ;;
  Darwin:arm64)
    TAUT_ARCHIVE="taut-${TAUT_VER}-aarch64-apple-darwin.tar.gz"
    TAUT_SHA="50aeec9712cb2636a7285db7d16fbff94418ad0a0c9a1f060a6fe2a5abbc09cc"
    KOVA_ARCHIVE="kova-${KOVA_VER}-universal-apple-darwin.tar.gz"
    KOVA_SHA="b5aedb10dc16e8e16903522f708b622fb2a0470fadd33ef7b87ad76b9b070206"
    Z3_ARCHIVE=""
    Z3_SHA=""
    ;;
  Darwin:x86_64)
    TAUT_ARCHIVE="taut-${TAUT_VER}-x86_64-apple-darwin.tar.gz"
    TAUT_SHA="868c11d8544d5447508d0de7ecbeb5d8b7638e9dd2567fa81a4efa2ad677f469"
    KOVA_ARCHIVE="kova-${KOVA_VER}-universal-apple-darwin.tar.gz"
    KOVA_SHA="b5aedb10dc16e8e16903522f708b622fb2a0470fadd33ef7b87ad76b9b070206"
    Z3_ARCHIVE=""
    Z3_SHA=""
    ;;
  *)
    echo "ERROR: unsupported host ${OS}/${ARCH}; install taut, kova, and z3 manually." >&2
    exit 1
    ;;
esac

verify_sha256() {
  local expected="$1"
  local file="$2"
  if command -v sha256sum >/dev/null 2>&1; then
    printf '%s  %s\n' "$expected" "$file" | sha256sum -c -
  else
    printf '%s  %s\n' "$expected" "$file" | shasum -a 256 -c -
  fi
}

TC="$ROOT/.toolchain"
trap 'rm -rf "$TC" "$ROOT/.taut"' EXIT
mkdir -p "$TC/taut" "$TC/kova" "$TC/z3" "$TC/wrappers" "$TC/cache"

curl -fsSL --proto '=https' --proto-redir '=https' \
  -o "$TC/taut.tar.gz" \
  "https://github.com/taut-lang/taut/releases/download/${TAUT_VER}/${TAUT_ARCHIVE}"
verify_sha256 "$TAUT_SHA" "$TC/taut.tar.gz"
tar -xzf "$TC/taut.tar.gz" -C "$TC/taut"

curl -fsSL --proto '=https' --proto-redir '=https' \
  -o "$TC/kova.tar.gz" \
  "https://github.com/taut-lang/kova/releases/download/${KOVA_VER}/${KOVA_ARCHIVE}"
verify_sha256 "$KOVA_SHA" "$TC/kova.tar.gz"
tar -xzf "$TC/kova.tar.gz" -C "$TC/kova"

Z3_BIN_REAL=""
Z3_NEEDS_WRAP=0
if command -v z3 >/dev/null 2>&1; then
  Z3_BIN_REAL="$(command -v z3)"
elif [ -n "$Z3_ARCHIVE" ]; then
  curl -fsSL --proto '=https' --proto-redir '=https' \
    -o "$TC/z3.zip" \
    "https://github.com/Z3Prover/z3/releases/download/z3-${Z3_VER}/${Z3_ARCHIVE}"
  verify_sha256 "$Z3_SHA" "$TC/z3.zip"
  python3 -m zipfile -e "$TC/z3.zip" "$TC/z3"
  Z3_BIN_REAL="$(find "$TC/z3" -type f -path '*/bin/z3' | head -n 1)"
  test -n "$Z3_BIN_REAL"
  chmod +x "$Z3_BIN_REAL"
  Z3_NEEDS_WRAP=1
else
  echo "ERROR: z3 not found in PATH; install z3 first (e.g. brew install z3 / apt install z3)." >&2
  exit 1
fi

TAUT_BIN="$(find "$TC/taut" -type f -path '*/bin/taut' | head -n 1)"
TAUT_STD="$(find "$TC/taut" -type d -path '*/share/taut/std' | head -n 1)"
KOVA_BIN_REAL="$(find "$TC/kova" -type f -path '*/bin/kova' | head -n 1)"
test -n "$TAUT_BIN" && test -n "$TAUT_STD" && test -n "$KOVA_BIN_REAL" && test -n "$Z3_BIN_REAL"
chmod +x "$TAUT_BIN" "$KOVA_BIN_REAL"

# Under Nix devShell on older glibc hosts (e.g. Ubuntu 22.04), invoke prebuilt
# Linux binaries through Nix's dynamic linker without exporting LD_LIBRARY_PATH.
NIX_LD=""
NIX_LIB_PATH=""
if [ "$OS" = "Linux" ] && [ -n "${NIX_CC:-}" ] && [ -f "${NIX_CC}/nix-support/dynamic-linker" ]; then
  NIX_LD="$(cat "${NIX_CC}/nix-support/dynamic-linker")"
  add_lib_dir() {
    if [ -n "$1" ] && [ -d "$1" ]; then
      case ":$NIX_LIB_PATH:" in
        *":$1:"*) ;;
        *) NIX_LIB_PATH="${NIX_LIB_PATH:+$NIX_LIB_PATH:}$1" ;;
      esac
    fi
  }
  if [ -f "${NIX_CC}/nix-support/orig-libc" ]; then
    add_lib_dir "$(cat "${NIX_CC}/nix-support/orig-libc")/lib"
  fi
  for probe in "$(c++ -print-file-name=libstdc++.so.6 2>/dev/null || true)" \
               "$(cc -print-file-name=libgcc_s.so.1 2>/dev/null || true)" \
               "$(cc -print-file-name=libc.so.6 2>/dev/null || true)"; do
    case "$probe" in
      */*) add_lib_dir "$(dirname "$(readlink -f "$probe")")" ;;
    esac
  done
  for tok in ${NIX_LDFLAGS:-}; do
    case "$tok" in
      -L*) add_lib_dir "${tok#-L}" ;;
    esac
  done
fi

make_wrapper() {
  local name="$1"
  local real="$2"
  # Prefer direct execution whenever host glibc already runs the binary cleanly
  # (e.g. `kova v1.4.0` requires <= GLIBC_2.34, so Ubuntu 22.04 runs it directly
  # without injecting `--library-path` into /proc/self/cmdline).
  if "$real" --version >/dev/null 2>&1; then
    cat > "$TC/wrappers/$name" <<EOF
#!/bin/sh
exec "$real" "\$@"
EOF
  elif [ -n "$NIX_LD" ]; then
    if command -v patchelf >/dev/null 2>&1 && \
       patchelf --set-interpreter "$NIX_LD" --set-rpath "$NIX_LIB_PATH" "$real" 2>/dev/null && \
       "$real" --version >/dev/null 2>&1; then
      cat > "$TC/wrappers/$name" <<EOF
#!/bin/sh
exec "$real" "\$@"
EOF
    else
      cat > "$TC/wrappers/$name" <<EOF
#!/bin/sh
exec "$NIX_LD" --library-path "$NIX_LIB_PATH" "$real" "\$@"
EOF
    fi
  else
    cat > "$TC/wrappers/$name" <<EOF
#!/bin/sh
exec "$real" "\$@"
EOF
  fi
  chmod +x "$TC/wrappers/$name"
}

make_wrapper taut "$TAUT_BIN"
make_wrapper kova "$KOVA_BIN_REAL"
if [ "$Z3_NEEDS_WRAP" = "1" ]; then
  make_wrapper z3 "$Z3_BIN_REAL"
fi

TAUT_STD_DIR="$TAUT_STD" \
TAUT_CACHE_DIR="$TC/cache" \
KOVA_BIN="$TC/wrappers/kova" \
PATH="$TC/wrappers:$PATH" \
"$TC/wrappers/taut" build --backend kova --opt O3 cli/main.taut -o "$OUT"

"$OUT" --help >/dev/null
