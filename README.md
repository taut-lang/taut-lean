# `taut-lean` — Pure-Taut Formal Core Library & Independent Lean 4 Kernel

`taut-lean` is a **100% Pure-Taut** (zero C, zero Python, zero `unsafe{}`) formal verification library and independent proof kernel, structured around two strictly layered packages:

1. **`formal_core/` — Lean-Independent Formal Verification Library** (zero imports from `lean_kernel/`): reusable, self-certifying mathematical and formal-methods engines designed for the broader Taut ecosystem (independent proof certificate checkers, proof-producing E-graph / congruence closure, self-certifying CDCL SAT solver, arbitrary-precision `BigNat`/`BigInt`, hash-consed arenas, generation caches, streaming NDJSON).
2. **`lean_kernel/` — Lean 4.36.0 Independent Proof Kernel (`L1`/`L2` Yardstick)**: a semantically faithful independent checker for **Lean 4.36.0** (`leanexport` **3.1.0** NDJSON) that validates capability completeness and compatibility against 701 real-world theorems, aligned with the [Taut Formal Horizon Roadmap](docs/research/taut-formal-horizon-2026-12-17/README.md#3-怎样验收完整-lean-兼容).

## Architecture

| Layer | Directory | Contents |
|---|---|---|
| **Lean-Independent Formal Library** | [`formal_core/`](formal_core/) | Zero-cost nominal IDs (`ids.taut`), arbitrary-precision `BigNat` (`bigint.taut`) & signed `BigInt` (`signed.taut`), generation-stamped `IntCache`/`IntPairCache` (`cache.taut`), hash-consed `NameArena` (`name.taut`), universe `LevelArena` with `max` distributivity & exact `imax` case splits (`level.taut`), zero-DOM `Bytes` `JsonCursor` (`ndjson.taut`), **fail-closed independent certificate checkers** (`proof_cert.taut`: exact `BigInt` `FarkasCert`, `EufCert`, `BvBoundsCert`, `LratCert`), **proof-producing congruence-closure E-graph** (`egraph.taut` → `EufCert`), and **self-certifying LRAT-producing CDCL SAT solver** (`sat.taut` → `LratCert` / verified model). |
| **Lean 4.36.0 Kernel (L1/L2)** | [`lean_kernel/`](lean_kernel/) | Cache-line-interleaved `ExprArena` with O(1) `loose_bvar_range`, flat memoization & watermark rollback (`expr.taut`), zero-alloc slice De Bruijn `instantiate`/`abstract`/`subst_level_params` (`expr_ops.taut`), `Environment` & `LocalCtx` (`env.taut`), unboxed WHNF with inline beta-on-unfold, zeta/delta/iota/K/Quot/14 `Nat` ops/`String` UTF-8 literals/`Proj` (`whnf.taut`), unboxed `is_def_eq` with proof irrelevance, function/structure/unit eta & lazy delta heights (`def_eq.taut`), bidirectional type checker & `axiom`/`def`/`thm`/`opaque`/`quot` checking (`typecheck.taut`), full mutual/indexed/reflexive/nested inductive & independent canonical recursor verification (`inductive.taut`, `inductive_rec.taut`), iterative bitmask transitive axiom auditor (`axioms.taut`), streaming L1/L2 NDJSON loader (`loader.taut`, `loader_driver.taut`). |
| **CLI** | [`cli/main.taut`](cli/main.taut) | Standalone `taut-lean check [--strict] [--allow-axiom <name>]... [--roots <file>] [--verbose] <bundle.ndjson>` (with `--verbose` parse/check/audit phase breakdown). |
| **Test Suites** | [`tests/`](tests/) | [`formal_core_test.taut`](tests/formal_core_test.taut) (core data structures + universe `max`/`imax` torture), [`formal_engines_test.taut`](tests/formal_engines_test.taut) (proof certs + E-graph + CDCL/LRAT positive & negative controls), [`kernel_test.taut`](tests/kernel_test.taut), [`kernel_arena_test.taut`](tests/kernel_arena_test.taut) & [`kernel_inductive_arena_test.taut`](tests/kernel_inductive_arena_test.taut) (Lean 4.36.0 Kernel Arena positive & adversarial negative conformance suite). |
| **Archived Research** | [`docs/research/`](docs/research/README.md) | Frozen baseline research packages and corpus manifests (`evidence/{core,kernel,keel}.json`). |

## Lean-Independent `formal_core` Engines

Every reasoning engine in `formal_core/` separates **untrusted proof search** from a tiny, zero-Z3, fail-closed **certificate checker** (`proof_cert.taut`) using exact `BigInt` arithmetic (zero `i128` overflow):

- **`FarkasCert` (`proof_cert.taut`)**: verifies nonnegative `BigInt` Farkas combinations of linear inequalities (`<=` and `<`) canceling all variable coefficients to exact `0` and deriving `0 <= rhs < 0` (or `0 < rhs <= 0`).
- **`BvBoundsCert` (`proof_cert.taut`)**: independently recomputes arbitrary-width (`1..=4096` bits) signed/unsigned exact & modular-wrap intervals in `BigInt` and certifies empty-interval contradictions (`lo > hi`).
- **`EGraph` → `EufCert` (`egraph.taut` + `proof_cert.taut`)**: path-compressed Union-Find + Nieuwenhuis–Oliveras proof forest with congruence-closure worklist `rebuild()` and DAG-memoized `explain()` exporting minimal `AssertEq`/`Refl`/`Symm`/`Trans`/`Congr` certificates verified by `EufCert.verify(...)`.
- **`SatSolver` → `LratCert` (`sat.taut` + `proof_cert.taut`)**: 2-watched-literals CDCL solver with 1-UIP conflict analysis, activity + phase-saving branching, bounded fuel (`Unknown` on exhaustion), model verification (`verify_model`), and exact LRAT RUP hint recording verified independently by `LratCert.verify(...)` (tested on `PHP(3,2)`, `PHP(4,3)`, `PHP(5,4)`, Tseitin `K4` parity contradiction, and 3-SAT).

## Quick Start

```bash
# 1. Verify formal contracts & run all 24 unit/engine/Kernel-Arena tests (live_objects == 0 on both Kova & LLVM AOT)
taut test tests --backend kova
taut test tests --backend aot

# 2. Build optimized native Lean 4.36.0 checker binary (Kova -O3 Pure-Taut RT or LLVM -O3)
taut build --backend kova --opt O3 cli/main.taut -o build/taut-lean
# or: taut build --backend llvm --opt O3 cli/main.taut -o build/taut-lean

# 3. Verify an exported Lean 4.36.0 NDJSON 3.1.0 bundle (Strict Mode by default)
./build/taut-lean check --strict --roots core.roots core.ndjson

# 4. Compatible Mode (explicitly allowlist additional axioms such as Lean.ofReduceBool)
./build/taut-lean check --allow-axiom Lean.ofReduceBool --roots my.roots my.ndjson
```

### Axiom Budget Policy (`lean_kernel`)

- **Strict Mode (default / `--strict`)**: permits **only** Lean's 3 standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`). Rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom with `UnpermittedAxiom` (exit code `1`).
- **Compatible Mode (`--allow-axiom <name>`, repeatable)**: explicitly allowlists named additional axioms while still computing and reporting the exact transitive axiom closure of every requested root theorem.

## Real-World Lean 4.36.0 Corpus Replay (`leanexport 3.1.0`)

Measured single-threaded (3-run median wall time & peak RSS via `/usr/bin/time -l`) on **Apple M4 Max** (macOS 27.0.1, `taut 0.6.1`, Lean `v4.36.0`) against fresh NDJSON 3.1.0 exports matching [`docs/research/taut-formal-horizon-2026-12-17/evidence/{core,kernel,keel}.json`](docs/research/taut-formal-horizon-2026-12-17/README.md#22-实测一--建立首批-lean-回归语料):

- Commands:
  - `taut-lean`: `./taut-lean check --strict --roots <corpus>.roots <corpus>.ndjson` (built with `taut build --backend kova --opt O3` and `--backend llvm --opt O3`)
  - `leanchecker`: `leanchecker --from-export <corpus>.ndjson`
  - `nanoda_bin`: `nanoda_bin <config.json>` (`num_threads: 1`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)

| Corpus | Roots | NDJSON Records | Size | `taut-lean` (`kova -O3`) | `taut-lean` (`llvm -O3`) | `leanchecker --from-export` | `nanoda_bin` (1 thread) | Transitive Axioms |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`CoreTautSoundness`** | 15/15 | 278,848 | 15.1 MB | **0.35s** / 59.9 MB | **0.42s** / 69.1 MB | 1.00s / 82.7 MB | 0.44s / 41.8 MB | `['Classical.choice', 'Quot.sound', 'propext']` |
| **`TautKernelMetatheory`** | 104/104 | 266,387 | 13.5 MB | **0.68s** / 63.2 MB | **0.93s** / 72.0 MB | 1.56s / 80.8 MB | 0.78s / 56.9 MB | `['Classical.choice', 'Quot.sound', 'propext']` |
| **`KeelMetatheory`** | 582/582 | 596,503 | 29.6 MB | **1.67s** / 123.6 MB | **2.31s** / 124.0 MB | 3.48s / 107.3 MB | 2.07s / 106.4 MB | `['Classical.choice', 'Quot.sound', 'propext']` |
| **Total** | **701/701** | **1,141,738** | **58.2 MB** | **2.70s** (`0` CoW clones) | **3.66s** | 6.04s | 3.29s | Exact 3 standard axioms |

- **Phase breakdown (`kova -O3 --verbose`)**: `core` 350ms (`parse=83ms check=254ms audit=12ms`), `kernel` 691ms (`parse=71ms check=606ms audit=12ms`), `keel` 1,754ms (`parse=157ms check=1,568ms audit=28ms`).
- **Memory & verification integrity**: `0` CoW clones observed across all 596,503 records of `keel.ndjson` (`TAUT_TRACE_COW=1`), `live=0` across all 24 tests on both Kova and LLVM AOT, `0` `unsafe{}` / `0` TCB sites (`4,851` CLI / `7,503` test-suite formal proofs verified).

## Current Scope & Roadmap Boundary

Per [§3 of the Formal Horizon Roadmap](docs/research/taut-formal-horizon-2026-12-17/README.md#3-怎样验收完整-lean-兼容):
- **Delivered here**: Lean-independent `formal_core/` verification stack (exact `BigInt` Farkas/EUF/BvBounds/LRAT checkers + proof-producing E-graph + LRAT-producing CDCL SAT solver), `L1`/`L2` Independent Lean 4.36.0 Kernel verified across all 701 project roots (2.24x faster than `leanchecker` under Kova `-O3`) + 24-test Kernel Arena positive & adversarial conformance suite + cross-platform CI (`macos-latest`, `ubuntu-24.04`, `ubuntu-24.04-arm`).
- **Not yet claimed**: full [Kernel Arena](https://arena.lean-lang.org/) / full Mathlib closure benchmarking, machine-checked soundness metatheory for `taut-lean` itself, and `L3–L5` (`.lean` source parser/elaborator, `Lean.Meta` metaprogramming, standalone toolchain).
