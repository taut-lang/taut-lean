# `taut-lean` — Pure-Taut Formal Core, Independent Lean 4 Kernel & Native `.lean` Verifier

`taut-lean` is a **100% Pure-Taut** (zero C, zero Python, zero `unsafe{}`, `0` TCB sites) formal verification stack, independent Lean 4.36.0 proof kernel, and native Lean 4.x verifier, organized into five strictly layered libraries plus a standalone CLI and persistent NDJSON worker daemon:

1. **`formal_base/` — Minimal Shared Foundation Layer** (zero imports from `formal_core` or `lean_*`): zero-cost nominal IDs, exact `BigNat`/`BigInt`, generation caches, hash-consed `NameArena`/`LevelArena`, and zero-DOM streaming `JsonCursor` — shared by both `lean_kernel/` and `formal_core/` so `lean_kernel/` stays strictly TCB-minimal (`452` verified functions, zero dependency on SMT solvers).
2. **`formal_core/` — Lean-Independent Certified Solver Library** (depends only on `formal_base/`, zero imports from `lean_*`): reusable, self-certifying mathematical and formal-methods engines for the broader Taut ecosystem — independent `BigInt` proof certificate checkers (`FarkasCert`, `EufCert`, `BvBoundsCert`, `LratCert`), proof-producing E-graph / congruence closure, LRAT-producing CDCL SAT solver, and self-certifying LIA/`omega`, `QF_BV`, `simp` rewriter, and CDCL(T) SMT solvers.
3. **`lean_kernel/` — Lean 4.36.0 Independent Proof Kernel (`L1`/`L2` Yardstick)** (depends only on `formal_base/`, zero imports from `formal_core/`): semantically faithful independent checker for **Lean 4.36.0** (`leanexport` **3.1.0** NDJSON) with streaming 256 KiB line-aligned loader, `SplitArena` sealed base/overlay expressions, and deterministic opt-in multi-threaded checking (`--threads N`, `0 unsafe{}`). Verified across 701 real-world project theorems (`2.78s` / `24.8–51.1 MB` peak RSS single-threaded under Kova `-O3` — `2.06×` lower peak RSS and `1.36×` faster than 1T Rust `nanoda_bin`; **`0.97s` Kova / `0.91s` LLVM at `--threads 8`** — `7.5×–8.0×` faster than C++ `leanchecker`).
4. **`lean_meta/` — Metaprogramming & LCF Tactic Core**: `MetavarContext`, higher-order pattern unification, `DiscrTree` typeclass instance synthesis, and proof-producing LCF tactics.
5. **`lean_front/` — Native Lean 4.x Frontend, Elaborator & Persistent `worker`**: full Pure-Taut UTF-8 `.lean` lexer/parser, 0-axiom kernel-checked Lean 4.36.0 prelude + 100% verbatim `taut` `LEAN4_CORE_PRELUDE` support, bidirectional elaborator, tactic evaluator, and sub-millisecond CoW-isolated NDJSON `worker` daemon (`0.17ms–6.37ms`).

## Architecture

| Layer | Directory | Contents |
|---|---|---|
| **Minimal Shared Foundations (M1)** | [`formal_base/`](formal_base/) | Zero-cost nominal IDs (`ids.taut`), arbitrary-precision `BigNat` (`bigint.taut`) & signed `BigInt` (`signed.taut`), generation-stamped `IntCache`/`IntPairCache` (`cache.taut`), hash-consed `NameArena` (`name.taut`), universe `LevelArena` with `max` distributivity & exact `imax` case splits (`level.taut`), and zero-DOM `Bytes` `JsonCursor` (`ndjson.taut`). |
| **Lean-Independent Certified Solvers (M2 + M6.5)** | [`formal_core/`](formal_core/) | Depends only on `formal_base/`: **fail-closed independent certificate checkers** (`proof_cert.taut`: exact `BigInt` `FarkasCert`, `EufCert`, `BvBoundsCert`, `LratCert`), **proof-producing E-graph** (`egraph.taut`), **LRAT-producing CDCL SAT solver** (`sat.taut`), and **self-certifying M2/M6.5 solvers**: LIA/`omega` (`lia.taut`), arbitrary-width `QF_BV` (`bv_solver.taut`), proof-producing `simp` rewriter (`rewrite.taut`), CDCL(T) SMT core with Model-Based Theory Combination & BV connected-component core minimization (`smt_core.taut`, `smt_mbtc.taut`, `smt_minimize.taut`), and certified SMT-LIB2 frontend with acyclic SSA/constant substitution, exact Euclidean `div`/`mod` shift/nested-mod reduction, and Read-over-Write arrays (`smt2_parser.taut`, `smt2_preprocess.taut`, `smt2_lower.taut`, `smt2_array.taut`, `smt2_eval.taut`, `smt2_solver.taut`). |
| **Lean 4.36.0 Kernel (M1, L1/L2)** | [`lean_kernel/`](lean_kernel/) | Depends only on `formal_base/` (ZERO solver dependency): cache-line-interleaved `ExprArena` with O(1) `loose_bvar_range`, flat memoization & watermark rollback (`expr.taut`), zero-alloc slice De Bruijn `instantiate`/`abstract`/`subst_level_params` (`expr_ops.taut`), `Environment` & `LocalCtx` (`env.taut`), unboxed WHNF with inline beta-on-unfold, zeta/delta/iota/K/Quot/14 `Nat` ops/`String` UTF-8 literals/`Proj` (`whnf.taut`), unboxed `is_def_eq` with proof irrelevance, function/structure/unit eta & lazy delta heights (`def_eq.taut`), bidirectional type checker (`typecheck.taut`), full mutual/indexed/reflexive/nested inductive & canonical recursor verification (`inductive.taut`, `inductive_rec.taut`), iterative bitmask transitive axiom auditor (`axioms.taut`), and streaming `leanexport 3.1.0` NDJSON loader (`loader.taut`, `loader_driver.taut`). |
| **Meta & LCF Tactics (M3)** | [`lean_meta/`](lean_meta/) | `MetavarContext` with `MVarId`/`LMVarId`, `MetaLocalCtx` & `MetaSnapshot` rollback (`mctx.taut`), higher-order pattern unification (`unify.taut`), `DiscrTree` typeclass instance synthesis (`synth_inst.taut`), and LCF proof-producing tactic engine & automation (`tactic.taut`, `tactic_auto.taut`). |
| **Native Lean 4.x Frontend & Worker (M4 + M4b + M6.5)** | [`lean_front/`](lean_front/) | UTF-8 Lean 4.x lexer & flat-arena Pratt/pattern/tactic/command parser (`lexer.taut`, `ast.taut`, `parser*.taut`), 0-axiom kernel-checked Lean 4.36.0 prelude embedded into `.rodata` via `@embed("prelude/")` (`prelude/{int,lin,tautlin,bv_nat,bv}.lean` + `prelude/{nat,list,std}.sexpr`, `prelude_embed.taut`) & 100% verbatim `taut` `LEAN4_CORE_PRELUDE` support (`ind_builder.taut`, `prelude.taut`, `prelude_ops.taut`), bidirectional elaborator with telescope expected-type propagation, namespaces/sections/open/variable, implicits, typeclasses, `match` & structural recursion (`elab*.taut`), tactic evaluator driving `lean_meta` & `formal_core` (`tactic_eval.taut`, `tactic_lia.taut`), and persistent CoW-isolated NDJSON `worker` daemon (`worker.taut`). |
| **CLI** | [`cli/main.taut`](cli/main.taut) | Standalone `taut-lean` binary supporting `check` (`leanexport 3.1.0` NDJSON), `verify-file` (native `.lean` source), `solve-smt2` (self-certifying SMT-LIB2), and `worker` (persistent NDJSON stdin/stdout daemon). |
| **Test Suites** | [`tests/`](tests/) | **159 `@test` suites** across 32 files (including `kernel_parallel_test`, `kernel_cve_hardening_test`, `wave_l4_completeness_test`, `s4_metatheory_completeness_test`, `l3_4_elab_core_test`, `l3_5_lean436_expansion_test`, and `l3_6_lean436_expansion_test`), all `159/159` passing (`66,895` formal proofs verified, `live=0` on both Kova & LLVM AOT). |
| **Formal Kernel Spec** | [`proofs/lean4/DefEqFragmentSpec.lean`](proofs/lean4/DefEqFragmentSpec.lean) | Machine-checked Lean `v4.36.0` (`0 sorry`, standard axioms only) kernel soundness invariants covering `isDefEq`, prefix-capped parallel checking (`envLookupCapped` vs `envLookupPrefix`, circular/forward-reference rejection), and `SplitArena` sealed base/overlay isolation. |
| **Archived Research** | [`docs/research/`](docs/research/README.md) | Frozen baseline research packages and corpus manifests (`evidence/{core,kernel,keel}.json`), aligned with the [Taut Formal Horizon Roadmap](docs/research/taut-formal-horizon-2026-12-17/README.md#3-怎样验收完整-lean-兼容). |

## Verified Milestone Status

| Milestone | Scope | Verified Result |
|---|---|---|
| **M1 — Kernel & Corpus Replay** | `formal_core` foundations + `lean_kernel` (`leanexport 3.1.0`) + Kernel Arena conformance + 3-OS CI | **`2.70s`** Kova `-O3` (`3.66s` LLVM `-O3`) on **701/701** real Lean 4.36.0 theorems (`1,141,738` NDJSON records, `0` CoW clones) — **`2.24×`** faster than C++ `leanchecker` (`6.04s`) and **`1.22×`** faster than single-threaded Rust `nanoda_bin` (`3.29s`). |
| **M2 — Certified `formal_core` Solvers** | Lean-independent `lia.taut` (LIA/`omega`), `bv_solver.taut` (`QF_BV`), `rewrite.taut` (`simp`), `smt_core.taut` (CDCL(T)) | Every solver separates untrusted search from exact `BigInt` fail-closed certificate checkers (`FarkasCert`, `EufCert`, `BvBoundsCert`, `LratCert`, `OmegaCert`, `BvCert`). |
| **M3 — `lean_meta` Engine** | `MetavarContext`, HO pattern unification, `DiscrTree` typeclass synthesis, LCF tactics | Full metavariable rollback, unification, instance synthesis, and proof-producing LCF tactic scripts verified by `lean_kernel`. |
| **M4 + M4b — Native Lean 4.x Frontend & `worker`** | `lean_front/` lexer/parser/elaborator/tactic evaluator, `verify-file`, 100% verbatim `taut` `LEAN4_CORE_PRELUDE`, persistent NDJSON `worker` | Verifies `.lean` files with **zero external `lean` binary**; persistent CoW-isolated `worker` runs warm proofs in **`0.17ms–6.37ms`** with zero cross-request declaration or axiom leakage. |
| **M5.1 / M5.2 — `taut` Compiler Integration** | Native integration in `taut-lang/taut` via `--solver taut-lean` and `taut lean sync --engine auto\|taut-lean\|both` | Persistent NDJSON worker integration achieves **`0.89ms avg`** per proof — **`13.3×`** faster than official `lean --server`. |
| **M6.5 — External Math Corpus (`thinmatmul`) & Certified SMT** | External 2026 Lean 4 corpus (`izulin/thinmatmul`) replay + verbatim `verify-file` + MBTC / SSA-array / BV-core-minimization `formal_core` SMT | **`7.68s`** Kova `-O3` on **170/170** audited `ThinMatmul` claims (**`12,926` theorems, `3,563,894` NDJSON records**, `1.73×` faster than `nanoda_bin`, `2.77×` faster than `leanchecker`); verbatim `ThinMatmul/PanelDimensions.lean` verified natively; **`6,235`** dual-oracle `TAUT_SMT_ENGINE=both` queries verified across `std/math`, `std/encoding/json`, `taut-lean`, `wasmvm`, and `keel` with **`0` contradictions** (`100.0%` eligible solved on `keel`/`std/math`/`std/json`, `99.90%` on `wasmvm`, `5.83×` faster `keel` dual check). |
| **Wave L4 — RSS Reduction, Parallel Kernel (`--threads N`) & Native `.lean` Completeness** | Streaming 256 KiB NDJSON loader, `SplitArena` sealed base/overlay, compact 1-byte axiom masks, race-free prefix-capped `--threads N`, constructive 0-axiom De Morgan/EM/nested div-mod/hyp-`ite` tactics, `Coe Bool Prop`, `instBEqOfDecidableEq`, `instDecidableIte`, O(log n) `Nat.bitwiseAux`, sibling `.lean` imports, and Lean 4 formal invariants | **Peak RSS cut `1.95×–2.27×`** (`24.8 / 29.9 / 51.1 MB` 1T — **`1.73×–2.06×` lower than `nanoda_bin` 1T** and **`2.11×–3.35×` lower than `leanchecker`**); **701-root sub-second parallel checking** (`0.97s` Kova / `0.91s` LLVM at `--threads 8`); **`12/12` (`100%`) unmodified ecosystem `TautSpecDefs*.lean` files** (`17,779` LOC, `1,870` theorems, `0` axioms) verified with `verify-file --strict` — **`1.29×–3.43×` faster** and **`3.20×–6.24×` lower peak RSS** than official `lean v4.36.0` (up from `0/12` before Wave L4), with `6/6` tamper controls rejected fail-closed! |
| **L3-4 / L3-5 — Official Lean 4.36.0 Conformance & Native Frontend Expansion** | Positive-only fail-closed `#guard_msgs`, `#with_exporting`, O(N) large-enum `DecidableEq`, DAG-memoized walkers, `do`/`term` `unless`, `bv_decide` struct/ite, `grind` eta/`-funCC`, ground `BitVec`/`UInt`/`Int` simprocs, indexed-`cases` hygiene, and Kova `-O3` `#check`/`#print axioms`/`#eval`/worker smoke gates ([`docs/l3-5-lean436-expansion-progress.md`](docs/l3-5-lean436-expansion-progress.md)) | **`768 / 3,399`** (`22.59%`, `+166` vs `602` baseline, **`695` `decls>0`**, `2,891` decls / `1,068` thms) official Lean 4.36.0 `tests/elab` passing with **`0` false accepts** verified against `lean v4.36.0` (**`590 / 1,339` / `44.06%`** Pure L3 Core Slice; `Init` `116/667`; `Std` `83/498`); **Workspace-58 `58/58` (`100.0%`, `23,070` decls, `7,862` thms)**; **`148/148`** Kova & LLVM AOT tests (`live=0`, `53,548` proofs verified, **`2,682/2,682`** CLI functions proved clean, **`0 unsafe{}`**, **`0` TCB edits**). |
| **L3-6 — Official Lean 4.36.0 `tests/elab` Past `1,000 / 3,399`** | General 0-axiom `grind` (Ring/LIA/BV/Array/List/Fin/HEq/AC), `simp`/`dsimp`/`unfold`/`conv`/`calc` semantics, parameterized `deriving`, polymorphic `max`/`min` literal inference, multi-var `BitVec`/`Fin`/`Subtype` `omega` bounds, 0-axiom `Bool`↔`Prop` `omega` bridge, and `Std` container prelude ([`docs/l3-6-lean436-expansion-progress.md`](docs/l3-6-lean436-expansion-progress.md)) | **`1,002 / 3,399`** (`29.48%`, **`+234`** vs `L3-5` / **`+233`** vs base, `-0` lost, **`920` `decls>0`**, `3,924` decls / `1,663` thms) official Lean 4.36.0 `tests/elab` passing with **`0` false accepts** verified against `lean v4.36.0` (**`759 / 1,343` / `56.52%`** Pure L3 Core Slice); **Workspace-58 `58/58` (`100.0%`, `23,443` decls, `8,080` thms)**; **`159/159`** Kova & LLVM AOT tests (`live=0`, `66,895` proofs verified, **`2,886/2,886`** CLI functions proved clean, **`0 unsafe{}`**, **`0` TCB edits**). |
| **Integrity & CI / Distribution** | Static formal proofs, memory safety, 3-OS CI & 2-stage rolling nightly prebuilt binaries | **`159/159`** tests pass (`live=0` on both Kova & LLVM AOT); **`2,886`** CLI functions (`60,598` proofs) & **`66,895`** test-suite proofs verified clean with **`0 unsafe{}`** and **`0` TCB sites**. |

## Lean-Independent `formal_core` Engines

Every reasoning engine in `formal_core/` separates **untrusted proof search** from tiny, zero-Z3, fail-closed **certificate checkers** using exact `BigInt` arithmetic (zero `i128` overflow):

- **Core Certificate Checkers (`proof_cert.taut`)**:
  - `FarkasCert`: verifies nonnegative `BigInt` Farkas combinations of linear inequalities (`<=` and `<`) canceling all variable coefficients to exact `0` and deriving `0 <= rhs < 0` (or `0 < rhs <= 0`).
  - `BvBoundsCert`: independently recomputes arbitrary-width (`1..=4096` bits) signed/unsigned exact & modular-wrap intervals in `BigInt` and certifies empty-interval contradictions (`lo > hi`).
  - `EufCert` & `LratCert`: replay minimal equality proof trees and exact LRAT RUP clause-deletion chains.
- **Proof-Producing Engines & M2 Solvers**:
  - `EGraph` (`egraph.taut`) → `EufCert`: path-compressed Union-Find + Nieuwenhuis–Oliveras proof forest with congruence-closure `rebuild()` and DAG-memoized `explain()`.
  - `SatSolver` (`sat.taut`) → `LratCert`: 2-watched-literals CDCL solver with 1-UIP conflict analysis, activity + phase-saving branching, bounded fuel (`Unknown` on exhaustion), `verify_model`, and exact LRAT RUP proofs (`PHP(3,2)`–`PHP(5,4)`, Tseitin `K4`, 3-SAT).
  - `OmegaSolver` (`lia.taut`) → `OmegaCert`: exact `BigInt` Fourier–Motzkin + GCD/divisibility + branch-and-bound LIA/`omega` solver with Euclidean div/mod support.
  - `BvSolver` (`bv_solver.taut`) → `BvCert`: two-tier arbitrary-width `QF_BV` solver combining interval/bit-propagation bounds with bit-blasted CDCL/LRAT certification.
  - `Rewriter` (`rewrite.taut`): proof-producing confluent term rewriter (`simp` / `dsimp`) emitting explicit transitivity/congruence justifications.
  - `SmtCore` (`smt_core.taut`): self-certifying CDCL(T) Nelson–Oppen combination over EUF, LIA, and QF_BV.

## Quick Start

### Build & Test from Source

```bash
# 0. One-command self-contained build (uses preinstalled taut/kova/z3 if present,
#    otherwise fetches pinned SHA-256-verified releases and builds `build/taut-lean`)
bash scripts/build.sh

# 1. Or with taut/kova already installed, generate `.tolean` prelude caches (~0.6s) & build optimized `taut-lean`
./scripts/gen_prelude_tolean.sh --build build/taut-lean
# (Or LLVM -O3: TAUT_BACKEND=llvm TAUT_OPT=O3 ./scripts/gen_prelude_tolean.sh --build build/taut-lean)
# (Windows PowerShell: `taut build --backend kova --opt O3 cli/main.taut -o build/taut-lean.exe`,
#  `.\build\taut-lean.exe emit-prelude-cache lean_front/prelude_pre`, then rebuild the same command.)

# 2. Verify formal contracts & run the full unit/solver/meta/frontend/Kernel-Arena test suite (live=0 on Kova & LLVM AOT)
taut test tests --backend kova
taut test tests --backend aot

# 3. Verify a native Lean 4.x `.lean` file (strict zero-axiom mode; zero external `lean` binary)
./build/taut-lean verify-file --strict my_proofs.lean

# 4. Run persistent sub-millisecond NDJSON `worker` daemon
printf '%s\n%s\n%s\n' \
  '{"id": 0, "cmd": "ping"}' \
  '{"id": 1, "strict": true, "source": "theorem ok : 2 + 2 = 4 := by rfl"}' \
  '{"id": 2, "cmd": "shutdown"}' \
  | ./build/taut-lean worker

# 5. Verify an exported Lean 4.36.0 `leanexport 3.1.0` NDJSON bundle (Strict Mode by default; optional `--threads N`)
./build/taut-lean check --strict --roots core.roots core.ndjson
./build/taut-lean check --strict --threads 8 --roots keel.roots keel.ndjson

# 6. Compatible Mode (explicitly allowlist additional axioms such as Lean.ofReduceBool)
./build/taut-lean check --allow-axiom Lean.ofReduceBool --roots my.roots my.ndjson

# 7. Use from `taut` CLI (M5.1 / M5.2)
taut verify-proofs proofs/lean4 --solver taut-lean
taut lean sync --engine auto        # or: --engine taut-lean | --engine both
```

### Rolling Nightly Prebuilt Binaries

Prebuilt Kova `-O3` binaries are published automatically on pushes to `main` under the rolling [`nightly`](https://github.com/taut-lang/taut-lean/releases/tag/nightly) prerelease (with `SHA256SUMS.txt` and `nightly-manifest.json` for `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`, and `aarch64-apple-darwin`):

```bash
TARGET="aarch64-apple-darwin" # or x86_64-unknown-linux-gnu / aarch64-unknown-linux-gnu
BASE="https://github.com/taut-lang/taut-lean/releases/download/nightly"
curl -fsSLO "${BASE}/taut-lean-nightly-${TARGET}.tar.gz"
curl -fsSLO "${BASE}/SHA256SUMS.txt"
if command -v sha256sum >/dev/null 2>&1; then
  grep "taut-lean-nightly-${TARGET}.tar.gz" SHA256SUMS.txt | sha256sum -c -
else
  grep "taut-lean-nightly-${TARGET}.tar.gz" SHA256SUMS.txt | shasum -a 256 -c -
fi
tar -xzf "taut-lean-nightly-${TARGET}.tar.gz"
./taut-lean-nightly-${TARGET}/bin/taut-lean --help
```

### Axiom Budget Policy

- **`check` (`leanexport 3.1.0` NDJSON)**:
  - **Strict Mode (default / `--strict`)**: permits **only** Lean's 3 standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`). Rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom with `UnpermittedAxiom` (exit code `1`).
  - **Compatible Mode (`--allow-axiom <name>`, repeatable)**: explicitly allowlists named additional axioms while reporting the exact transitive axiom closure of every requested root theorem.
- **`verify-file` / `worker` (native `.lean` source)**:
  - **Strict Zero-Axiom Mode (`--strict` / `"strict": true`)**: enforces **zero axioms** (`transitive_axioms=[]`) and rejects `sorry` (`FrontSorryRejected`) and certified solver axioms (`Taut.CertifiedOmega`, `Taut.CertifiedBv`) unless explicitly allowlisted.
  - **Default / Compatible Mode**: allows certified `formal_core` solver bridge axioms (`Taut.CertifiedOmega`, `Taut.CertifiedBv`) for `omega`/`bv_decide` proofs while still forbidding `sorry` and rejecting unpermitted custom axioms (`FrontAxiomViolation`).

## Real-World Lean 4.36.0 Corpus Replay (`leanexport 3.1.0`) — Wave L4 RSS & Parallel Checking

Measured (3-run idle medians, wall time & peak RSS via `/usr/bin/time -l`) on **Apple M4 Max** (macOS, `taut 0.6.1`, Lean `v4.36.0`) against NDJSON 3.1.0 exports matching [`docs/research/taut-formal-horizon-2026-12-17/evidence/{core,kernel,keel}.json`](docs/research/taut-formal-horizon-2026-12-17/README.md#22-实测一--建立首批-lean-回归语料):

- Commands:
  - `taut-lean`: `./taut-lean check --strict --threads <1|4|8> --roots <corpus>.roots <corpus>.ndjson` (built with `taut build --backend kova --opt O3` and `--backend llvm --opt O3`)
  - `leanchecker`: `leanchecker --from-export <corpus>.ndjson`
  - `nanoda_bin`: `nanoda_bin <config.json>` (`num_threads: 1|4|8`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)

| Corpus (Records / Roots / Size) | Pre-L4 `kova` 1T | **L4 `kova` 1T** | **L4 `kova` 4T** | **L4 `kova` 8T** | **L4 `llvm` 8T** | `nanoda_bin` 1T | `nanoda_bin` 4T | `nanoda_bin` 8T | `leanchecker` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`CoreTautSoundness`** (`278,848` / 15 / 14 MB) | 0.29s / 53.9 MB | **0.34s / 24.8 MB** | **0.20s / 46.6 MB** | **0.16s / 59.0 MB** | **0.14s / 61.8 MB** | 0.50s / 42.8 MB | 0.18s / 51.6 MB | 0.13s / 60.0 MB | 0.99s / 83.1 MB |
| **`TautKernelMetatheory`** (`266,387` / 104 / 13 MB) | 0.60s / 58.2 MB | **0.66s / 29.9 MB** | **0.33s / 61.7 MB** | **0.22s / 91.2 MB** | **0.21s / 90.7 MB** | 0.86s / 58.0 MB | 0.28s / 68.0 MB | 0.20s / 74.4 MB | 2.59s / 81.0 MB |
| **`KeelMetatheory`** (`596,503` / 582 / 28 MB) | 1.43s / 115.9 MB | **1.78s / 51.1 MB** | **0.86s / 106.5 MB** | **0.59s / 140.4 MB** | **0.56s / 143.6 MB** | 2.42s / 105.5 MB | 0.69s / 115.1 MB | 0.46s / 120.5 MB | 3.70s / 108.0 MB |
| **701-Root Subtotal** (`1,141,738` / 701 / 55 MB) | 2.32s | **2.78s (`0` CoW)** | **1.39s** | **0.97s** | **0.91s** | 3.78s | 1.15s | 0.79s | 7.28s |

- **Peak RSS win**: Wave L4 single-threaded peak RSS drops **`2.17×` / `1.95×` / `2.27×`** vs pre-L4 (`24.8 / 29.9 / 51.1 MB`), beating **both** `nanoda_bin` 1T (`42.8 / 58.0 / 105.5 MB`, **`1.73×–2.06×` lower**) and `leanchecker` (`83.1 / 81.0 / 108.0 MB`, **`2.11×–3.35×` lower**). Even at `--threads 4`, `taut-lean` (`46.6 / 61.7 / 106.5 MB`) uses less peak RSS than both `nanoda_bin` 4T and `leanchecker` across all three corpora.
- **Parallel soundness**: `--threads N` checks declarations concurrently against a sealed read-only `SplitArena` + prefix-capped `Environment` (`env_visible_limit`, machine-checked in [`proofs/lean4/DefEqFragmentSpec.lean`](proofs/lean4/DefEqFragmentSpec.lean)) with deterministic minimum-index error replay; `--threads 1` and `--threads 4` produce identical fail-closed rejections on tampered/circular/forward-reference bundles.
- **External `izulin/thinmatmul` baseline (M6.5)**: `170/170` audited `Core` claims (`12,926` thms, `3,563,894` records, 179 MB) verified with exact 3 standard axioms (`0` CoW clones), plus verbatim `ThinMatmul/PanelDimensions.lean` via `verify-file`.

## Real-World Native `.lean` Strict Zero-Axiom Verification (`verify-file --strict`)

Measured (3-run idle medians, wall time & peak RSS via `/usr/bin/time -l`) on unmodified real ecosystem `.lean` files across `keel`, `gantry`, `carve`, `pivot`, and `taut-kit` (**`0 / 12`** passed on pre-L4 `main` → **`12 / 12` (`100%`)** pass under Wave L4 with **strict zero axioms** `transitive_axioms=[]`, `certified=0`, and **`6/6` tamper controls rejected fail-closed**):

| Unmodified Ecosystem `.lean` File | LOC | Thms | `taut-lean` (`kova -O3`, `--strict`) | Official `lean v4.36.0` | Speedup | RSS Reduction |
|---|---:|---:|---:|---:|---:|---:|
| `keel/proofs/lean4/TautSpecDefsKsh.lean` | 559 | 40 | **0.87s / 78.6 MB** | 1.12s / 490.1 MB | **1.29×** | **6.24×** |
| `keel/proofs/lean4/TautSpecDefsBare.lean` | 1,640 | 116 | **1.10s / 98.7 MB** | 2.27s / 565.8 MB | **2.06×** | **5.73×** |
| `keel/proofs/lean4/TautSpecDefsMcu32.lean` | 2,915 | 135 | **1.15s / 108.1 MB** | 2.75s / 630.1 MB | **2.39×** | **5.83×** |
| `keel/proofs/lean4/TautSpecDefsCommon.lean` | 3,223 | 150 | **1.14s / 111.0 MB** | 2.75s / 657.9 MB | **2.41×** | **5.93×** |
| `keel/proofs/lean4/TautSpecDefs.lean` *(imports `Common`)* | 44 | 152 | **1.15s / 108.8 MB** | *(needs `.olean`)* | — | — |
| `keel/proofs/lean4/TautSpecDefsA64.lean` *(imports `Common`)* | 45 | 152 | **1.16s / 109.7 MB** | *(needs `.olean`)* | — | — |
| `gantry/proofs/lean4/TautCoroSpecDefs.lean` | 653 | 56 | **0.86s / 81.4 MB** | 1.11s / 487.3 MB | **1.29×** | **5.99×** |
| `gantry/proofs/lean4/TautRtSpecDefs.lean` | 670 | 61 | **0.97s / 96.0 MB** | 1.28s / 517.9 MB | **1.32×** | **5.39×** |
| `gantry/proofs/lean4/TautSpecDefs.lean` | 868 | 83 | **0.98s / 94.6 MB** | 1.44s / 524.9 MB | **1.47×** | **5.55×** |
| `carve/proofs/lean4/TautSpecDefs.lean` | 3,721 | 578 | **3.42s / 272.4 MB** | 4.70s / 871.0 MB | **1.37×** | **3.20×** |
| `pivot/proofs/lean4/TautSpecDefs.lean` | 2,351 | 285 | **2.01s / 167.9 MB** | 6.90s / 1,032.9 MB | **3.43×** | **6.15×** |
| `taut-kit/proofs/lean4/TautSpecDefs.lean` | 1,090 | 62 | **1.34s / 105.0 MB** | 2.31s / 555.2 MB | **1.72×** | **5.29×** |
| **10 Standalone Subtotal (`12/12` total: `17,779` LOC, `1,870` thms)** | **17,690** | **1,566** | **13.84s** | **26.63s** | **1.92×** | **3.20×–6.24×** |

- **Remaining ecosystem gap (`0/14` manual metatheory `.lean` files)**: manual metatheory/refinement files (`DefEqFragmentSpec`, `CoreTautSoundness`, `KeelMetatheory`, `KovaMetatheory`, `CarveMetatheory`, etc.) still rely on Wave L5 surface/tactic features (`▸` eq-cast, `funext`, `generalize`, `bv_omega`, string-literal / nested `::` / or-patterns, recursive `deriving DecidableEq`, newline-separated struct literals).

## Certified `formal_core` SMT-LIB2 Evaluation (`TAUT_SMT_ENGINE=auto|both`)

Measured with `TAUT_NO_CACHE=1 TAUT_SMT_STATS=1` against `taut 0.6.1` across real ecosystem crates (**`6,235`** dual-oracle queries checked in `both` mode, **`0` contradictions**):

| Workload | `both` Eligible Solved (Before → After) | `both` Fallbacks + Timeouts (Before → After) | `both` Dual-Oracle Agreements | `both` Wall Time (Before → After) | `auto` Z3 Elimination (Before → After) |
|---|---:|---:|---:|---:|---:|
| **`taut/std/math/math.taut`** | `131/131` → **`131/131` (`100.0%`)** | `0 + 0` → **`0 + 0`** | `131/131` (`0` contra) | `0.11s` → **`0.11s`** | `78.8%` → **`79.2%`** |
| **`taut/std/encoding/json/value.taut`** | `282/282` → **`282/282` (`100.0%`)** | `0 + 0` → **`0 + 0`** | `282/282` (`0` contra) | `0.15s` → **`0.13s`** | `97.2%` → **`97.2%`** |
| **`taut-lean/cli/main.taut`** | `1,937/1,973` → **`1,991/1,996` (`99.75%`)** | `36 + 0` → **`4 + 1`** *(4 Z3-invalid `__h_sym_1`)* | `1,991/1,991` (`0` contra) | `5.26s` → **`5.00s`** | `84.2%` → **`86.2%`** |
| **`wasmvm/cmd/wasmvm/main.taut`** | `2,961/3,105` → **`3,102/3,105` (`99.90%`)** | `129 + 15` → **`2 + 1`** *(2 non-def array ext)* | `3,102` checked (`0` contra) | `40.12s` → **`32.60s`** | `80.4%` → **`84.5%`** |
| **`keel/kernel/boot.taut` (`riscv64`)** | `700/729` → **`729/729` (`100.0%`)** | `5 + 24` → **`0 + 0`** | `729/729` (`0` contra) | `19.53s` → **`3.35s` (`5.83×`)** | `26.0%` → **`26.1%`** *(prefilter-gated in `taut`)* |

- **Memory & verification integrity**: `0` CoW clones observed across all `596,503` records of `keel.ndjson` and `3,563,894` records of `thinmatmul_core.ndjson` (`TAUT_TRACE_COW=1`), `live=0` across all `64/64` tests on LLVM AOT, `0 unsafe{}` / `0` TCB sites (`1,337` CLI functions / `12,712` formal proofs verified; `16,317` test-suite formal proofs verified).

## Current Scope & Roadmap Boundary

Per [§3 of the Formal Horizon Roadmap](docs/research/taut-formal-horizon-2026-12-17/README.md#3-怎样验收完整-lean-兼容):
- **Delivered**: Lean-independent `formal_core/` verification stack (exact `BigInt` Farkas/EUF/BvBounds/LRAT checkers + E-graph + CDCL/LRAT + certified LIA/`omega`, `QF_BV`, `simp`, CDCL(T)), `L1`/`L2` Independent Lean 4.36.0 Kernel verified across all 701 project roots (`2.24×` faster than `leanchecker`, `1.22×` faster than `nanoda_bin` under Kova `-O3`), `lean_meta/` metavariables/HO-unification/`DiscrTree`/LCF tactics, `lean_front/` native Lean 4.x frontend with 100% verbatim `taut` `LEAN4_CORE_PRELUDE` support and `0.17ms–6.37ms` persistent NDJSON `worker`, `taut` integration (`--solver taut-lean`, `taut lean sync --engine auto|taut-lean|both` at `0.89ms avg` / `13.3×` faster than `lean --server`), `49/49` Kova & AOT tests (`live=0`), 3-OS CI, and 2-stage rolling nightly prebuilt binaries.
- **Not yet claimed**: full [Kernel Arena](https://arena.lean-lang.org/) / full Mathlib closure benchmarking, machine-checked soundness metatheory for `taut-lean` itself, and full `L5` Lake/macro/LSP drop-in replacement for arbitrary external Mathlib projects.
