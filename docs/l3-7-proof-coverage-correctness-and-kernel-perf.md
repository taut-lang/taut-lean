# Wave L3-7 — Proof Coverage, Correctness, 1T/8T Kernel Performance & Lean 4.36.0 Conformance

**Branch**: `feat/l37-conformance-and-1t-mathlib-perf` (base: `4941398`)  
**Engineering Priority Order**: (1) Proof Coverage -> (2) Correctness -> (3) Performance Superiority -> (4) Features & Compatibility

---

## 1. Priority 1 — Proof Coverage (`0-sorry` Lean 4 Proofs, SHA-256 Pins, Function-Level Coverage)

### 1.1 Lean 4.36.0 `0-sorry` Metatheory Suite (`80 -> 135` Theorems, `+55` / `+69%`)
Verified with official Lean 4.36.0 (`cd proofs/lean4 && lake build && lake setup-file ...`, `0` errors, `0` warnings, `0` `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

| Lean 4 Proof File | Theorems | `taut-lean --strict --no-cache` Self-Verification | Scope |
|---|---:|---|---|
| `proofs/lean4/DefEqFragmentSpec.lean` | 41 | **VERIFIED** (`decls=93, thms=41, axioms=0`) | DefEq cache soundness, fuel/depth fail-closed, epoch/vis-limit invalidation, `.tolean` prelude axiom firewall |
| `proofs/lean4/ArenaKernelSoundness.lean` | 65 *(+26)* | Lean 4.36.0 verified (`0 sorry`) | RFC 3629 SWAR UTF-8, `BigNat`, universe `imax`/level normalization, `FastPairCache`, `instantiate2`/`instRev`/`app_arg_exact`, `whnf_nat`, `eta`/K-rule/proj, `axioms.taut` bitmask, parallel `atomicMinUpdate` |
| `proofs/lean4/FormalCoreAndPkgSoundness.lean` *(NEW)* | 29 *(+29)* | **VERIFIED** (`decls=58, thms=31, axioms=0, transitive_axioms=[]`) | Farkas LIA (+ negative control), SAT/CDCL/RUP/model checking, EUF congruence & disequality, P5a `lean_pkg` seal/hygiene/forbidden axioms, P4 sorry-name rejection, P5b `lean_exec` cert tamper/withheld/nonstd-axiom rejection, SHA-256 pin manifest tamper rejection |
| **Total** | **135** *(+55)* | `2/3` self-verified; `3/3` Lean 4.36.0 verified | **0 `sorry`**, **0 custom axioms** |

### 1.2 Cryptographic SHA-256 Source-Token Pin Auditor (`tools/check_pins/main.taut`, `verify/pins.txt`)
- Pure-Taut **`tools/check_pins/main.taut`** compiled with Kova `-O3` (`build/check-pins`, `111,528` bytes, `3,198` proofs verified).
- **`52/52` critical TCB functions pinned** in `verify/pins.txt` across all 6 TCB layers (`formal_base/`, `lean_kernel/`, `formal_core/`, `lean_pkg/`, `lean_fragment/`, `lean_exec/`, `lean_front/tolean_decode.taut`, and `tools/check_pins/main.taut`).
- **`./build/check-pins --self-test`**: `52/52` verified + **`3/3` fail-closed tamper negative controls rejected** (1-token source edit, 1-hex-char pin tamper, nonexistent Lean theorem & injected `sorry`).

### 1.3 Function-Level Proof Coverage (`tautc-pure check --proof-coverage` & `taut check --report-traps`)
| Scope / Package | Total Fns | `AutoProvedByKernel` | `NeedsProofOrSpec` | Covered % | Residual Traps / `W0466` |
|---|---:|---:|---:|---:|---|
| **`tools/check_pins/main.taut`** *(NEW TCB tool, `--require-full-coverage`)* | **17** | **17** *(12 exact, 5 transparent)* | **0** | **100.0%** | **0 traps, 0 `W0466`** |
| **`formal_base/` diff** (`validate_utf8_bytes`, `validate_utf8_bytes_scan`, `utf8_err_text`) | **3** | **3** *(2 exact, 1 transparent)* | **0** | **100.0%** | **0 traps, 0 `W0466`** |
| `formal_base` (full package) | 182 | 57 *(6 exact, 51 transparent)* | 125 | 31.3% | `0 W0466` |
| `formal_core` (full package) | 461 | 152 *(0 exact, 152 transparent)* | 309 | 33.0% | — |
| `lean_kernel` (full package) | 409 | 73 *(9 exact, 64 transparent)* | 336 | 17.8% | `def_eq_nat.taut`: 0 traps |
| `lean_pkg` (full package) | 122 | 43 *(0 exact, 43 transparent)* | 79 | 35.2% | — |
| `lean_fragment` (full package) | 86 | 25 *(2 exact, 23 transparent)* | 61 | 29.1% | — |
| `lean_exec` (full package) | 190 | 51 *(0 exact, 51 transparent)* | 139 | 26.8% | — |
| `lean_meta` (full package) | 273 | 35 *(2 exact, 33 transparent)* | 238 | 12.8% | — |

---

## 2. Priority 2 — Correctness & Soundness Verification (`0` False Accepts, `0` Crashes, `live=0`)

- **Full `taut-lean` test suite** (`TAUT_LEAN_REQUIRE_EMBEDDED_PRELUDE=1 taut test --backend kova tests`): **`184/184` PASS, `0` failed, `184/184` `live=0` (`0` leaks)**, `77,019` proofs verified (preserves 100% of P4 52-fixture suite, P5a `lean_pkg`, P5b `lean_exec`, `formal_core` SMT, kernel CVE/arena/eta/inductive/parallel, `tolean` cache, plus new `tests/l3_7_lean436_expansion_test.taut` and `tests/kernel_mathlib_perf_test.taut`).
- **Embedded zero-axiom prelude**: `VERIFIED [embedded-prelude-cache] lin=1664907B bv=3077882B axioms=0`.
- **`lean-kernel-arena` `bugs/`** (`/tmp/lean_kernel_arena_src/arena-tests/bad/bugs/`): **`56/56` 100% REJECTED** at both `--threads 1` and `--threads 4` (**`0` false accepts, `0` crashes/SIGBUS**).
- **Ecosystem `TautSpecDefs*.lean`**: **`12/12` PASS** (`axioms=0`, `certified=0`, `transitive_axioms=[]`).
- **Repository hygiene & x86-64 `-O3` stack gate**:
  - `taut fmt --check .`: PASS.
  - `lint_style --changed-since 4941398 --strict --deny-warnings --max-file-loc 1450 --dag-config arch_dag.txt .`: **0 DAG violations (11 packages, 204 files), 0 style/modularity violations (105 changed files)**.
  - `0` `unsafe {}` blocks in production code; `0` new `.py` files.
  - Linux `x86_64-unknown-linux-gnu --opt O3` codegen: **0 `E_RECURSIVE_STACK_FRAME_LIMIT`** errors.
- **Fixes for `taut` Metatheory rejections**:
  - `MirMetatheory.lean`: fixed L463 (4-cons `tail` pattern binding) & L580 (recursive `by match` theorem WF) -> advances to L615.
  - `VerifyMetatheory.lean`: fixed L907/L1156 (`List.isPrefixOf`/`isSuffixOf`), L1228 (9-ctor `simp [def]` spine unwinding), & L1812 (0-axiom `List.filterMap`) -> advances to L1912.
  - `TautKernelMetatheory.lean`: fixed L1486 (`funext s; split; · rename_i hs`) & L1488 (ground `Lam`-headed `simpa`) -> verifies lines `1–2300` (`225` theorems, `0` axioms).

---

## 3. Priority 3 — Interleaved 3-Run Median 1T & 8T Kernel Performance (`4941398` vs `HEAD`)

Measured with 1 warmup + 3 interleaved runs (`Base 4941398` vs `Head L3-7`, both Kova `-O3`, `/usr/bin/time -l` Peak RSS):

| Workload | Base `4941398` (med3) | Head `L3-7` (med3) | Speedup / RSS Delta |
|---|---:|---:|---:|
| `init_prelude_310.ndjson` (`--arena --threads 1`) | 0.073s / 14.3 MB | **0.067s** / 18.5 MB | **1.10× (+8.8%)** |
| `init_prelude_310.ndjson` (`--arena --threads 8`) | 0.053s / 21.9 MB | **0.049s** / 37.7 MB | **1.09× (+8.1%)** |
| `init_310.ndjson` (`--arena --threads 1`) | 16.344s / 376.5 MB | **15.160s / 363.6 MB** | **1.08× (+7.2%), -12.9 MB RSS** |
| `init_310.ndjson` (`--arena --threads 8`) | 5.716s / 661.1 MB | **4.793s / 560.6 MB** | **1.19× (+16.1%), -100.5 MB (-15.2%) RSS** |
| `std_310.ndjson` (`--arena --threads 1`) | 22.502s / 533.7 MB | **20.777s** / 539.0 MB | **1.08× (+7.7%)** |
| `std_310.ndjson` (`--arena --threads 8`) | 9.114s / 857.0 MB | **8.144s / 764.3 MB** | **1.12× (+10.6%), -92.7 MB (-10.8%) RSS** |
| `keel/proofs/lean4/TautSpecDefsCommon.lean` | 1.893s / 159.2 MB | **1.887s / 157.9 MB** | **1.00× (+0.3%), -1.3 MB RSS** |
| `carve/proofs/lean4/TautSpecDefs.lean` | 2.898s / 171.9 MB | 3.074s / 176.6 MB | 0.94× (-6.1%; still 1.53× vs Lean 4.36) |
| `pivot/proofs/lean4/TautSpecDefs.lean` | 2.666s / 115.8 MB | 3.430s / 120.8 MB | 0.78× (-28.7%; still 2.01× vs Lean 4.36) |

Key sound kernel optimizations: SWAR 8-byte ASCII UTF-8 fast path (`formal_base/ndjson.taut`), specialized 2-arg `ExprArena.instantiate2` & allocation-free `app_arg_exact` (`lean_kernel/expr_ops.taut`), lockstep app-prefix short-circuiting & syntactic non-proof short-circuit (`lean_kernel/def_eq.taut`), O(1) Nat offset cancellation (`lean_kernel/def_eq_nat.taut`), and reduced per-worker open-term allocations in `typecheck_iter.taut` / `whnf*.taut`.

---

## 4. Priority 4 — Official Lean 4.36.0 `tests/elab` Conformance (`3,399` Files, `0` False Accepts)

- **Before (`4941398`)**: `996 / 3,399` PASS (`verify-file --strict --no-cache`, 25s per-file timeout).
- **After (`L3-7`)**: **`1,152 / 3,399` PASS (`+156` net: `+158` gained, `2` regressed [`4251.lean`, `grind_fun_singleton.lean`], `8` timeouts, `0` crashes)**.
- **Differential Oracle Audit (`lean v4.36.0`)**:
  - `0` passing files with `error:` in `.expected.out`.
  - `156/158` newly gained files exit `0` under standalone `lean v4.36.0`; the other `2` (`deprecatedModule.lean`, `linterCoe.lean`) are valid positive Lean 4.36.0 files whose `#guard_msgs` only assert harness module name (`'elab.deprecatedModule'` vs `'_stdin'`) or Lean core-library linter environment -> **STRICT `0` FALSE ACCEPTS**.
