# taut-lean

**A formally verified, 100% Pure-Taut Lean 4.36.0 independent proof kernel, native `.lean` verifier, and certified solver library — `0 unsafe{}`, `0` TCB sites, single ~3.4 MB native binary.**

[![CI](https://github.com/taut-lang/taut-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/taut-lean/actions/workflows/ci.yml)
[![Pre-1.0](https://img.shields.io/badge/status-pre--1.0%20(v0.1.0)-f59e0b)](taut.toml)
[![Lean 4](https://img.shields.io/badge/Lean%204.36-808%20Theorems%20%C2%B7%200%20sorry-10b981)](proofs/lean4/DefEqFragmentSpec.lean)
[![Proof Coverage](https://img.shields.io/badge/Proof%20Coverage-100.00%25%20%C2%B7%209%2F9%20LOCKED__100-0ea5e9)](verify/proof_coverage_allowlist.txt)
[![Lean Kernel Arena](https://img.shields.io/badge/arena.lean--lang.org-0%20False%20Accepts-10b981)](https://arena.lean-lang.org/checker/taut-lean/)

`taut-lean` checks exported **Lean 4.36.0** proof bundles (`leanexport 3.1.0` NDJSON) and native `.lean` source files with **zero C, zero Rust, zero Python, and zero `unsafe{}`** — live on [`arena.lean-lang.org/checker/taut-lean/`](https://arena.lean-lang.org/checker/taut-lean/) with **0 false accepts**, backed by **100.00%** full-repo proof coverage and **808** `0-sorry` Lean 4.36.0 soundness theorems.

---

## Why taut-lean?

- **Minimal Zero-`unsafe{}` Proof Kernel (`lean_kernel/`)**: Strictly isolated from all SMT/tactic engines (depends only on `formal_base/`), implementing banked `ExprArena` slabs (`512 MiB` logical capacity with bounded RSS rollback), streaming 256 KiB NDJSON loading, prefix-capped deterministic `--threads N` parallel checking, and strict 3-axiom auditing (`propext`, `Classical.choice`, `Quot.sound`).
- **Live on Official Lean Kernel Arena (`0` False Accepts)**: Upstream in `leanprover/lean-kernel-arena` (**`234 / 234`** `bad/` rejected with **`0` false accepts**, **`12 / 12`** corner cases passed); PR `#39` closed the live `mathlib`/`magma-*` slab ceiling (`3.3×–4.8×` faster, `~150×` less sys time), `con-leche` worker RSS (`<= 64 MiB/worker`), and the sole `cedar` nested-inductive eta false reject (`257 / 258` `good/` with `0` false rejects), beating official Lean 4 on `ite-taken-branch-bad` (**`1.86×` faster, `2.39×` less RAM**).
- **Sub-Second Parallel Checking & Native `.lean` Verification**: Replays **701** real Lean 4.36.0 theorems in **`0.91–0.97s` at `--threads 8`** (`7.5×–8.0×` faster than C++ `leanchecker`) with **`1.73×–2.06×` lower peak RSS** than single-threaded Rust `nanoda_bin`; verifies **`1,002 / 3,399`** official Lean 4.36.0 `tests/elab` suites (`0` false accepts) and **`58 / 58`** ecosystem proof files natively (`1.29×–3.43×` faster & `3.2×–6.2×` less RAM than official `lean v4.36.0`), with a persistent CoW-isolated NDJSON `worker` (`0.17–6.37 ms`).
- **Offline Theorem Reuse & Native `def` Execution (`P5a` + `P5b`)**: Packs zero-sorry theorem libraries into SHA-256-sealed offline `.tautpkg` bundles (`pack-theorems` / `verify-bundle`) and evaluates verified native Lean `def` functions against the kernel WHNF oracle.
- **Full-Repo 100.00% Formal Certification**: **`9 / 9 LOCKED_100`** (`2,466 / 2,466` safe functions, `0 ALLOWLIST`, `0 unsafe{}`, `0` TCB sites), **`808`** `0-sorry` Lean 4.36.0 theorems across 10 Lean proof modules, **`285 / 285`** SHA-256 source pins, and **`219 / 219`** unit & Kernel Arena tests (`live=0` on Kova & LLVM AOT).

---

## 30-Second Quickstart

**Prerequisites**: [Taut](https://github.com/taut-lang/taut) (`>= 0.8.0`) & [Kova](https://github.com/taut-lang/kova) (`>= 1.4.0`), or download a prebuilt binary from the rolling [`nightly`](https://github.com/taut-lang/taut-lean/releases/tag/nightly) release.

```bash
# 1. Self-contained build (builds Kova -O3 standalone CLI + embedded .tolean prelude)
./scripts/gen_prelude_tolean.sh --build build/taut-lean

# 2. Verify a native Lean 4.x file offline (strict zero-axiom mode; no `lean` binary needed)
./build/taut-lean verify-file --strict my_proofs.lean

# 3. Verify an exported Lean 4.36.0 `leanexport 3.1.0` NDJSON bundle (multi-threaded)
./build/taut-lean check --strict --threads 8 --roots keel.roots keel.ndjson

# 4. Run persistent sub-millisecond NDJSON worker daemon
printf '%s\n%s\n%s\n' \
  '{"id": 0, "cmd": "ping"}' \
  '{"id": 1, "strict": true, "source": "theorem ok : 2 + 2 = 4 := by rfl"}' \
  '{"id": 2, "cmd": "shutdown"}' \
  | ./build/taut-lean worker

# 5. Run full unit + Kernel Arena test suite (live=0) & Lean 4 metatheory build
taut test tests --backend kova
(cd proofs/lean4 && lake build)
```

### Core CLI Commands

| Command | Purpose |
|---|---|
| `taut-lean check [--strict \| --allow-axiom A] [--threads N] <bundle.ndjson>` | Check exported Lean 4.36.0 (`leanexport 3.1.0`) bundles with transitive axiom audit |
| `taut-lean verify-file [--strict] <file.lean>` | Elaborate & kernel-check native `.lean` files offline (zero external `lean` binary) |
| `taut-lean worker` | Persistent CoW-isolated NDJSON stdin/stdout verification daemon (`0.17–6.37 ms` warm) |
| `taut-lean solve-smt2 <query.smt2>` | Run Lean-independent self-certifying `formal_core` CDCL(T) SMT solver (`BigInt` certs) |
| `taut-lean pack-theorems` / `verify-bundle` | Export & audit SHA-256-sealed offline Lean 4 theorem packages (`P5a`) |

---

## Verified Performance & Conformance Scorecard

| Workload / Suite | Measured Result | Baseline Comparison | Soundness / Parity |
|---|---|---|---|
| **Official Lean Kernel Arena (`bad/` + `good/`)** | **`234 / 234` bad rejected**, `12/12` corner cases, **`0` false rejects** (`cedar` closed) | Beats official Lean 4 on `ite-taken-branch-bad` (**`1.86×` faster, `2.39×` less RAM**) | **`0` false accepts** |
| **701 Real Lean 4.36.0 Theorems (1.14M records)** | **`0.97s` Kova / `0.91s` LLVM (`--threads 8`)** · `2.70s` 1T | **`7.5×–8.0×`** faster than C++ `leanchecker`; **`1.73×–2.06×`** lower 1T RSS than Rust `nanoda_bin` | Strict 3-axiom check |
| **External `ThinMatmul` Corpus (12,926 thms, 3.56M records)** | **`7.68s`** Kova `-O3` (`170 / 170` audited claims) | **`1.73×`** faster than `nanoda_bin`, **`2.77×`** faster than `leanchecker` | Exact parity |
| **12 Unmodified Ecosystem `TautSpecDefs*.lean` (1,870 thms)** | **`12 / 12` (`100%`)** via `verify-file --strict` | **`1.29×–3.43×`** faster & **`3.20×–6.24×`** lower Peak RSS vs `lean v4.36.0` | `6/6` tamper controls rejected |
| **Official Lean 4.36.0 `tests/elab` Native Frontend** | **`1,002 / 3,399`** (`56.52%` Pure L3 Core Slice) · Workspace-58 **`58/58`** | Persistent `worker`: **`0.89 ms avg`** (**`13.3×`** faster than `lean --server`) | **`0` false accepts** vs `lean v4.36.0` |
| **Dual-Oracle `formal_core` Certified SMT** | **`6,235`** live queries (`keel`, `wasmvm`, `std/math`, `std/json`) | `5.83×` faster `keel` dual check; exact `BigInt` proof certs | **`0` contradictions** |

> **Honest Pre-1.0 Scope**: `taut-lean` is pre-1.0 (`v0.1.0`). The native `.lean` frontend (`lean_front/`) targets verifiable Pure-Taut proof fragments and `Init`/`Std` core rather than full arbitrary Mathlib4 macro/metaprogramming plugins; full Mathlib4 checking runs through the independent `lean_kernel/` (`leanexport 3.1.0` NDJSON) pipeline.

---

## Layered Architecture & Formal Verification

```mermaid
flowchart TB
    BASE["formal_base/ — Minimal Foundation<br/>Nominal IDs · Exact BigNat/BigInt · Name/Level Arenas · Streaming JsonCursor"]
    KERNEL["lean_kernel/ — Independent Lean 4.36.0 Proof Kernel (ZERO Solver Deps)<br/>Banked ExprArena · WHNF · is_def_eq · Mutual/Nested Inductives · Axiom Audit · --threads N"]
    CORE["formal_core/ — Lean-Independent Certified Solvers<br/>E-Graph · CDCL/LRAT SAT · BigInt Omega/LIA · QF_BV · Confluent Rewriter · CDCL(T) SMT"]
    META["lean_meta/ — MetavarContext · HO Unification · DiscrTree · LCF Tactics"]
    FRONT["lean_front/ — Native .lean Lexer/Parser · Bidirectional Elab · Embedded Prelude · Worker · P5a/P5b"]

    BASE --> KERNEL
    BASE --> CORE
    KERNEL --> META
    CORE --> META
    META --> FRONT

    T1["Tier 1: 2,466/2,466 Safe (100.00%, 9/9 LOCKED_100, 0 unsafe{})"] -.-> KERNEL
    T3["Tier 3: 808 Lean 4.36.0 Theorems (0 sorry) + 285 SHA-256 Pins"] -.-> KERNEL
```

| Verification Layer (`D-53`) | Engine / Gate | Verified Coverage | Audit Standard |
|---|---|---|---|
| **Tier 1 · Static Proof Coverage** | `taut check` + Rule `A-12` ratchet | **`2,466 / 2,466` safe (`100.00%`)** · **`9 / 9 LOCKED_100`** · **`0 ALLOWLIST`** | **`0 unsafe{}`**, **`0` TCB sites**, `4,274/4,274` CLI closure proved clean |
| **Tier 3 · Lean 4.36.0 Kernel Metatheory** | `cd proofs/lean4 && lake build` (10 modules) | **`808` audited theorems · `0 sorry`** + **`285 / 285`** SHA-256 pins | Standard axioms `[propext, Classical.choice, Quot.sound]` only |
| **Unit, Tamper & Arena Suites** | `taut test tests --backend kova\|aot` | **`219 / 219` PASS (`live=0`)** across macOS ARM64, Linux x86_64/ARM64 | Strict `sorryAx`/tamper rejection & `60/60` common-fragment parity |

---

## Documentation & Ecosystem

- **[`docs/common-fragment-v1.md`](docs/common-fragment-v1.md)** · **[`docs/p5a-offline-lean-library-reuse.md`](docs/p5a-offline-lean-library-reuse.md)** · **[`docs/p5b-native-lean-exec.md`](docs/p5b-native-lean-exec.md)**
- **[`docs/l3-7-proof-coverage-correctness-and-kernel-perf.md`](docs/l3-7-proof-coverage-correctness-and-kernel-perf.md)** · **[`docs/research/README.md`](docs/research/README.md)**
- **[`taut-lang/taut`](https://github.com/taut-lang/taut)** · **[`taut-lang/kova`](https://github.com/taut-lang/kova)** · **[`taut-lang/taut-kit`](https://github.com/taut-lang/taut-kit)** · **[`arena.lean-lang.org/checker/taut-lean/`](https://arena.lean-lang.org/checker/taut-lean/)** · **[Live Taut Arena](https://taut-lang.github.io/taut-arena/)**

Contributions are welcome — ensure `taut fmt --check`, `taut test tests --backend kova`, `9/9 LOCKED_100` (`0 unsafe{}`), and `cd proofs/lean4 && lake build` (`0 sorry`) pass before opening a PR.
