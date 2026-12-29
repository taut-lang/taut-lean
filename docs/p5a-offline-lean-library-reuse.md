# P5a — Offline Reuse of Existing Lean 4 Libraries in Taut

This document specifies the **P5a Offline Lean 4 Library Reuse** pipeline implemented in pure Taut under `lean_pkg/` (Layer 2b, depending strictly on `std.*`, `formal_base`, and read-only `lean_kernel` with **0 TCB delta** and **0 `unsafe{}`**).

## 1. Overview & Trust Model

- **Publish once (with Lean 4 / `leanexport`)**: A library publisher exports a pinned Lean 4 module closure as Lean Export 3.1.0/3.2.0 NDJSON and packages it via `taut-lean pack-lib`.
- **Verify & consume 100% offline (zero Lean installation required)**: Consumers run `taut-lean verify-lib <dir> --strict` to cryptographically check and kernel-replay the sealed package purely with `taut-lean`'s independent `lean_kernel`, then inspect theorems via `taut-lean list-lib` and bind them via `[lean_deps]` (`taut_lean_dep.toml`) and generated Layer-3 `import std.proof` interface stubs (`stubs/<mod>.taut`).
- **Scope boundary (`P5a` vs `P5b`)**: `P5a` covers sound offline theorem/inductive packaging, independent kernel replay, transitive axiom auditing, Layer-3 zero-byte ghost stub emission, and adversarial tamper resistance. Runtime native execution of computable Lean `def`s belongs to `P5b` and is intentionally out of scope here.

## 2. CLI Commands

```bash
# 1. Verify export.ndjson through lean_kernel and emit sealed package directory
taut-lean pack-lib <export.ndjson> --name <pkg> --out <dir> \
  [--version <ver>] [--module-prefix <Prefix>] \
  [--strict | --allow-axiom <Ax>]... [--json]

# 2. Verify sealed package 100% offline (zero Lean binary required)
taut-lean verify-lib <dir> [--strict] [--json]

# 3. Inspect verified theorems & axioms (verifies canonical manifest seals first)
taut-lean list-lib <dir> [--module <Mod>] [--json]

# 4. Export kernel-verified Lean 4 theorems (`.ndjson` or `.lean`) to a sealed `.tautlean.json`
#    offline receipt bundle + canonical Taut D-85 v2 `@verify.lean_import` stubs
taut-lean export-theorems <input.ndjson|input.lean> --out <bundle.tautlean.json> \
  [--stubs-out <stubs.taut>] [--name <bundle>] [--module <mod>] \
  [--roots <file>] [--threads <n>] [--strict] [--ndjson] [--json]

# 5. Verify a sealed `.tautlean.json` (or `.tautlean.ndjson`) receipt bundle 100% offline
#    (zero Lean 4 re-checking required; fail-closed on tamper, disallowed axioms, duplicates)
taut-lean verify-bundle <bundle.tautlean.json> [--stubs <stubs.taut>] [--json]
```

## 3. Sealed Package Layout

```text
<out>/
├── lean-pkg.json          # Schema v1 manifest sealed by `decl_sha256` & `bundle_sha256`
├── export.ndjson          # Verbatim Lean Export 3.1.0/3.2.0 NDJSON (`export_sha256`)
├── taut_lean_dep.toml     # Deterministic `[lean_deps.<pkg>]` snippet for consumer `taut.toml`
└── stubs/
    └── <mod>.taut         # Layer-3 `import std.proof` ghost stubs (`stubs_sha256`)
```

## 4. Supported Lean 4 Common Fragment & Honest Opaque Boundary

| Lean 4 Construct | Taut Layer-3 Stub Translation | Soundness Note |
|---|---|---|
| `Prop`, `Type u`, `Sort u` | Polymorphic type params `[P]`, `[A]` | Zero-byte erased |
| `Nat` | `Int` + `requires x >= 0` | `Nat.sub` translates to truncated `if a >= b { a - b } else { 0 }` |
| `Bool`, `Int`, `String` | `Bool`, `Int`, `Text` | Direct scalar mapping |
| `List α`, `Option α` | `List[T]`, `Option[T]` | Polymorphic container mapping |
| `Eq` on `Nat`/`Int`/`Bool` | `lhs == rhs` (`requires`/`ensures`) or `LeanEq[T]` | Concrete SMT equality for standard-axiom theorems |
| `And`, `Or`, `Not`, `Iff` | `&&`/`||`/`!`/`==` (concrete) or `LeanAnd`/`LeanOr`/`LeanNot`/`LeanIff` | Polymorphic propositions keep explicit witness types |
| Non-dependent arrow `A -> B` | `fn(A) B` | Supported when domain & codomain are in fragment |
| Simple non-indexed `inductive` | `pub enum Name[...]` | Core prelude inductives documented without shadowing builtins |
| Higher-order / dependent / indexed types | `LeanOpaque` / `LeanProp` / opaque `pub ghost record` | **Honestly marked opaque — zero unsound erasure** |

## 5. Offline Verification & Tamper Resistance (`verify-lib`)

Every `taut-lean verify-lib <dir> [--strict]` invocation executes 7 fail-closed stages:

1. **Strict Manifest Parsing & Path Hygiene**: Rejects invalid UTF-8, malformed JSON, unknown/duplicate fields, wrong `schema_version != 1`, control/whitespace characters, symlinks, and path traversal (`..`, `/`, `\`).
2. **Cryptographic Seal Check (BEFORE Policy)**: Recomputes canonical `decl_sha256` for every theorem and top-level `bundle_sha256` (`PkgTamperedHash` on any mismatch).
3. **Export Integrity**: Computes FIPS 180-4 SHA-256 directly over raw `export.ndjson` bytes and checks against `export_sha256`.
4. **Axiom Policy Gate**: Under `--strict`, rejects non-strict packages and any axiom outside `{propext, Classical.choice, Quot.sound}` (including `sorryAx`).
5. **Independent Kernel Replay**: Re-runs `lean_kernel` from scratch over `export.ndjson` (zero trust in `lean-pkg.json` metadata).
6. **Full Metadata & Axiom Re-Derivation**: Re-derives every exported theorem's canonical `type_sexp`, `taut_sig`, exact transitive `axioms`, and `decl_sha256` from the freshly verified kernel environment and enforces bit-for-bit equality against `lean-pkg.json` (defeating re-sealed metadata/axiom forgery!).
7. **On-Disk Stub & Lock Verification**: Recursively walks `<dir>/stubs/` (rejecting symlinks, extra/rogue files, or missing files) and enforces exact bit-for-bit equality of every `.taut` stub, `stubs_sha256`, and `taut_lean_dep.toml`.
