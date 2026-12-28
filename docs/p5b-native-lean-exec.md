# P5b — Sound Native Execution of Supported Lean 4 Definitions & Verified Runtime-Semantics Correspondence

This document specifies the **P5b Native Execution & Runtime-Semantics Correspondence** pipeline implemented in pure Taut under `lean_exec/` (Layer 2d, depending strictly on `std.*`, `formal_base`, read-only `lean_kernel`, and `lean_pkg` with **0 TCB edits to `lean_kernel/`** and **0 `unsafe{}`**).

## 1. Trust Boundary & Core Soundness Rule

> A Lean 4 theorem ONLY attaches as a Taut `ensures` / Layer-3 `proof` contract on generated native executable code when ALL THREE hold:
>
> 1. **Executable Correspondence**: The Lean definition itself resides in a cryptographically sealed, `lean_kernel`-verified `.tlpkg` package (`P5a`) and passes strict executable fragment classification (`0` axioms in computational body, `0` `sorry`, `0` `Quot.lift`, `0` `opaque`/`extern`/`implemented_by`/`partial`/`unsafe`, and every `Nat.*` primitive shortcut symbolically verified via `lean_kernel.is_nat_op_verified`).
> 2. **Same-Package Verified Proof**: Every attached theorem is a kernel-verified `DK_THM` from the exact same `.tlpkg`, audited to depend only on standard Lean axioms (`{}`, `propext`, `Classical.choice`, `Quot.sound` — never `sorryAx` or opaque axioms).
> 3. **Matching Numeric & Primitive Semantics**: Runtime numeric representation matches the theorem's assumptions (`ExactBigNat` for unbounded Lean `Nat` theorems; `CheckedInt64NonNeg` withholds unbounded growing `Nat` arithmetic theorems; `MachineInt` targets fixed-width modular `UInt8`/`UInt16`/`UInt32`/`UInt64`/`Int64` & range-guarded `Fin` and withholds unbounded `Nat` theorems).

## 2. Supported Executable Fragment & Fail-Closed Rejections

| Category | Status | Representation & Guarantee |
|---|---|---|
| `Bool`, `Unit`, `String` | Supported | Direct `Bool`, `LeanUnit`, `Text` |
| `Nat` (`--nat-mode exact`, default) | Supported | Arbitrary-precision `LeanNat` (60-bit fast path + base-$2^{30}$ limbs), exact truncated `0 - 1 = 0`, `a / 0 = 0`, `a % 0 = a` |
| `Nat` (`--nat-mode checked-i64`) | Supported (bounded) | `Int` (`requires x >= 0`), exact `lean_nat_sub(a, b) = if a >= b { a - b } else { 0 }`; withholds unbounded arithmetic theorems |
| `Int` | Supported | Exact `LeanInt` (`OfNat`/`NegSucc`) in `ExactBigNat`; signed `Int` in bounded modes |
| `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Int64`, `Fin` | Supported | Native Taut machine integers with modular wrapping arithmetic + safe div/mod-by-0 (`Fin` range-guarded) |
| `Option`, `List`, `Prod`, `Sum`, custom finite/recursive ADTs | Supported | Generic/recursive `pub enum` + structural `rec`/`casesOn`/`recOn` lowering (including higher-order motives & multi-recursive-field ADTs) |
| `Prop` theorems (`DK_THM`) | Contract-only | Never emitted as runtime fn; attached as dual-verified direct `ensures` on matching `pub pure fn`, formal `pub trait LeanVerifiedContracts` contracts, and 0-byte `LeanThmWitness` ghost witnesses only when eligible |
| `Classical.choice`, custom `axiom`, `sorryAx` in def body | Rejected (`ExecUnsupported`) | Fail-closed (`ReasonClassicalAxiom` / `ReasonCustomAxiom`); theorems never bind to runtime code |
| `Quot` / `Quot.lift` / `Quot.ind` | Rejected (`ExecUnsupported`) | Fail-closed (`ReasonQuotient`) |
| `DK_OPAQUE`, `extern`, `implemented_by`, `partial`, `unsafe`, `IO.*` | Rejected (`ExecUnsupported`) | Fail-closed (`ReasonOpaqueOrExtern` / `ReasonUnsafeOrPartial`) |
| `Float` / `Float32` | Rejected by default | Fail-closed (`ReasonFloatExactness`) |

## 3. CLI Commands

```bash
# 1. Verify .tlpkg via lean_kernel, check executable fragment & emit self-contained .taut + SHA-256 cert
taut-lean emit-exec <pkg.tlpkg> --out <out.taut> \
  [--cert-out <cert.json>] [--decls a,b,...] \
  [--nat-mode exact|checked-i64|machine-int] [--strict] [--json]

# 2. Deterministically re-verify <emitted.taut> and <cert.json> against <pkg.tlpkg> (fail-closed)
taut-lean verify-exec <pkg.tlpkg> <emitted.taut> <cert.json> [--strict] [--json]
```

## 4. Correspondence Certificate (`taut-lean-exec-cert-v1`)

`cert.json` cryptographically binds `(pkg_sha256, export_sha256, lowering_mode, numeric_semantics, requested_decls, emitted_taut_sha256, decls[].lean_body_sha256, decls[].audited_primitives_used, eligible_theorems, withheld_theorems)` under FIPS 180-4 `cert_sha256`. `verify-exec` re-verifies `.tlpkg` through `LeanPkgVerifier` + `lean_kernel`, re-runs lowering & code emission from scratch, and enforces bit-for-bit equality against both `<emitted.taut>` and `<cert.json>`.
