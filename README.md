# `taut-lean` — Pure-Taut Independent Proof Kernel for Lean 4

`taut-lean` is a **100% Pure-Taut** (zero C, zero Python, zero `unsafe{}`) independent proof kernel for **Lean 4.36.0** (`leanexport` **3.1.0** NDJSON), delivering the **L1 (Proof Exchange)** and **L2 (Independent Kernel)** milestones of the [Taut Formal Horizon Roadmap](docs/research/taut-formal-horizon-2026-12-17/README.md#3-怎样验收完整-lean-兼容).

## Architecture

The repository is split cleanly so general formal-foundation data structures can be reused across the Taut ecosystem while keeping Lean 4's exact type theory isolated in `lean_kernel/`:

| Layer | Directory | Contents |
|---|---|---|
| **Formal Foundations** | [`formal_core/`](formal_core/) | Zero-cost nominal IDs (`ids.taut`), arbitrary-precision `BigNat` (`bigint.taut`), generation-stamped `IntCache`/`IntPairCache` (`cache.taut`), hash-consed `NameArena` (`name.taut`), Lean 4 `LevelArena` with `max` distributivity & exact `imax` case splits (`level.taut`), single-pass zero-DOM `Bytes` `JsonCursor` (`ndjson.taut`). |
| **Lean 4.36.0 Kernel (L1/L2)** | [`lean_kernel/`](lean_kernel/) | 32-byte flat POD `ExprArena` with O(1) `loose_bvar_range` & arena watermark rollback (`expr.taut`), O(DAG) De Bruijn `instantiate`/`abstract`/`subst_level_params` (`expr_ops.taut`), `Environment` & `LocalCtx` (`env.taut`), WHNF with beta/zeta/delta/iota/K/Quot/14 `Nat` ops/`String` literals/`Proj` (`whnf.taut`), `is_def_eq` with proof irrelevance, function/structure/unit eta & lazy delta heights (`def_eq.taut`), bidirectional type checker & `axiom`/`def`/`thm`/`opaque`/`quot` checking (`typecheck.taut`), full mutual/reflexive/nested inductive & independent canonical recursor verification (`inductive.taut`, `inductive_rec.taut`), iterative bitmask transitive axiom budget auditor (`axioms.taut`), streaming L1/L2 NDJSON loader (`loader.taut`, `loader_driver.taut`). |
| **CLI** | [`cli/main.taut`](cli/main.taut) | Standalone `taut-lean check [--strict] [--allow-axiom <name>]... [--roots <file>] [--verbose] <bundle.ndjson>`. |
| **Conformance & Negative Suite** | [`tests/`](tests/) | Unit & semantic conformance tests for `formal_core/` ([`formal_core_test.taut`](tests/formal_core_test.taut)) and `lean_kernel/` ([`kernel_test.taut`](tests/kernel_test.taut)). |
| **Archived Research** | [`docs/research/`](docs/research/README.md) | Frozen baseline research packages and corpus manifests (`evidence/{core,kernel,keel}.json`). |

## Quick Start

```bash
# 1. Verify formal contracts & run unit/conformance suite (all tests assert live_objects == 0)
taut test tests

# 2. Build optimized native binary (LLVM AOT, -O3)
taut build --backend llvm --opt O3 cli/main.taut -o build/taut-lean

# 3. Verify an exported Lean 4.36.0 NDJSON 3.1.0 bundle (Strict Mode by default)
./build/taut-lean check --roots core.roots core.ndjson

# 4. Compatible Mode (explicitly allowlist additional axioms such as Lean.ofReduceBool)
./build/taut-lean check --allow-axiom Lean.ofReduceBool --roots my.roots my.ndjson
```

### Axiom Budget Policy

- **Strict Mode (default / `--strict`)**: permits **only** Lean's 3 standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`). Rejects `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom with `UnpermittedAxiom` (exit code `1`).
- **Compatible Mode (`--allow-axiom <name>`, repeatable)**: explicitly allowlists named additional axioms while still computing and reporting the exact transitive axiom closure of every requested root theorem.

## Real-World Corpus Replay (`Lean 4.36.0` / `leanexport 3.1.0`)

Measured single-threaded on Apple Silicon macOS against fresh NDJSON 3.1.0 exports matching [`docs/research/taut-formal-horizon-2026-12-17/evidence/{core,kernel,keel}.json`](docs/research/taut-formal-horizon-2026-12-17/README.md#22-实测一--建立首批-lean-回归语料):

| Corpus | Roots | NDJSON Records | Size | `taut-lean` (`llvm -O3`) | `leanchecker --from-export` | `nanoda_bin` | Transitive Axioms |
|---|---:|---:|---:|---:|---:|---:|---|
| **`CoreTautSoundness`** | 15/15 | 278,848 | 15.1 MB | **1.91s** / 74.0 MB RSS | 0.93s / 86.0 MB RSS | 0.47s / 44.4 MB RSS | `['Classical.choice', 'Quot.sound', 'propext']` |
| **`TautKernelMetatheory`** | 104/104 | 266,387 | 13.5 MB | **5.16s** / 93.9 MB RSS | 1.43s / 84.0 MB RSS | 0.82s / 61.1 MB RSS | `['Classical.choice', 'Quot.sound', 'propext']` |
| **`KeelMetatheory`** | 582/582 | 596,503 | 29.6 MB | **12.80s** / 157.7 MB RSS | 3.54s / 112.6 MB RSS | 2.12s / 110.3 MB RSS | `['Classical.choice', 'Quot.sound', 'propext']` |
| **Total** | **701/701** | **1,141,738** | **58.2 MB** | **19.87s** (`live=0` over 955M allocs) | 5.90s | 3.41s | Exact 3 standard axioms |

### Negative & Tampered-Proof Controls

All adversarial inputs are rejected fail-closed with structured errors (exit code `1`, zero panics):
- Swapped proof `value` on `CoreTaut.eval_type_soundness` → `REJECTED [TypeMismatch]`
- Injected `Lean.ofReduceBool` axiom in Strict Mode → `REJECTED [UnpermittedAxiom]` (and cleanly accepted with `--allow-axiom Lean.ofReduceBool`)
- Dropped universe parameter on `Eq.symm` → `REJECTED [UniverseError]`
- Non-`Prop` theorem (`Nat`) → `REJECTED [NonPropTheorem]`
- Missing requested root theorem → `REJECTED [MissingRoot]`
- Non-positive inductive, universe-exceeding field, 2-ctor `Prop` large elimination (`Or.rec`), non-`Prop` projection from `Prop` structure, and tampered recursor reduction rule RHS → all rejected in [`tests/kernel_test.taut`](tests/kernel_test.taut).

## Current Scope & Roadmap Boundary

Per [§3 of the Formal Horizon Roadmap](docs/research/taut-formal-horizon-2026-12-17/README.md#3-怎样验收完整-lean-兼容):
- **Delivered here**: `L1` Proof Exchange (`leanexport 3.1.0`) and `L2` Independent Kernel verified across all 701 project roots + negative controls.
- **Not yet claimed**: full [Kernel Arena](https://arena.lean-lang.org/) / full Mathlib closure benchmarking, machine-checked soundness metatheory for `taut-lean` itself, and `L3–L5` (`.lean` source parser/elaborator, `Lean.Meta` metaprogramming, standalone toolchain).
