# `L3-5` Official Lean 4.36.0 Conformance Expansion, O(N) Large-Enum `DecidableEq`, 0-Axiom Tactics & Kova `-O3` Smoke Hardening

- **Target Reference Toolchain**: `leanprover/lean4@v4.36.0` (`arm64-apple-darwin24.6.0`)
- **Base Commit**: `0e4aafd` (`main`)
- **Work Branch**: `feat/lean436-frontend-expansion`
- **TCB Isolation Guarantee**: **`0` lines touched** in `formal_base/`, `formal_core/`, or `lean_kernel/` (`git diff --stat main..HEAD -- formal_base formal_core lean_kernel` is empty). All changes live strictly in `lean_front/`, `lean_meta/tactic.taut` (+5 lines), `tests/l3_5_lean436_expansion_test.taut`, `.github/workflows/{ci,nightly-bin}.yml`, `docs/l3-5-lean436-expansion-progress.md`, and `README.md`.

---

## 1. Headline Before (`0e4aafd` / `L3-4`) → After (`L3-5`) Metrics

### Official Lean 4.36.0 4-Suite Conformance (`./build/lean4-conformance scan --strict`)

All four official Lean 4.36.0 suites (**4,579** `.lean` files total) were scanned end-to-end with O(1) CoW-isolated 0-axiom prelude per file (`0` timeouts, `0` crashes), and **100%** of passing `tests/elab` files (**`768 / 768`**, including **`166 / 166`** newly passing files vs `0e4aafd`) were differentially cross-checked directly against official `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`:

| Official Lean 4.36.0 Suite | Total Files | Before `0e4aafd` PASS (`decls>0` / `=0`) | After `L3-5` PASS (`decls>0` / `=0`) | Delta (`%` Gain) | `TIMEOUT` / `CRASH` | Official `lean v4.36.0` Cross-Check |
|---|---:|---:|---:|---:|---:|---|
| **`tests/elab`** *(upstream `tests/lean/run`)* | `3,399` | `602` (`17.71%`) (`543` / `59`) | **`768` (`22.59%`) (`695` / `73`)** | **`+166` (`+27.6%`, `-0` lost)**; `decls>0`: **`+152` (`+28.0%`)** | `0` / `0` | **`768 / 768` (`100%`, `0` false accepts)**\* |
| **↳ Pure L3 Core Slice** *(excl. `import Lean`, `#guard_msgs`, `sorry`, `syntax`/`macro`/`elab`/`notation`)* | `1,339` | `573` (`42.79%`) (`528` / `45`) | **`590` (`44.06%`) (`544` / `46`)** | **`+17` (`-0` lost)**; `decls>0`: **`+16`** | `0` / `0` | **`590 / 590` (`100%`, `0` false accepts)** |
| **`src/lean/Init/**/*.lean`** | `667` | `116` (`17.39%`) (`26` / `90`) | **`116` (`17.39%`) (`26` / `90`)** | `0` (`-0` lost, `65` decls, `4` thms) | `0` / `0` | Installed official stdlib sources |
| **`src/lean/Std/**/*.lean`** | `498` | `83` (`16.67%`) (`9` / `74`) | **`83` (`16.67%`) (`9` / `74`)** | `0` (`-0` lost, `29` decls, `4` thms) | `0` / `0` | Installed official stdlib sources |
| **`tests/lean/**/*.lean`** *(`grind`/`sym`)* | `15` | `1` (`6.67%`) (`0` / `1`) | **`1` (`6.67%`) (`0` / `1`)** | `0` (`-0` lost) | `0` / `0` | Official `lean`: `6/15` |

- **Total Verified Declarations & Theorems in `tests/elab`**:
  - Declarations: **`1,994` → `2,891`** (**`+897` / `+45.0%`**)
  - Theorems: **`844` → `1,068`** (**`+224` / `+26.5%`**)
- \* *Differential audit note*: Among the `+166` newly passing `tests/elab` files, **`165 / 166`** exit `0` directly under `lean -R tests/ tests/elab/<file>`, and the single remaining file (`3547.lean`) emits only the `linter.defProp` style warning on `def foo2 : foo 2 = 0 := by simp? [foo]` and exits `0` under `lean -R tests/ -Dlinter.defProp=false`. Zero real errors, **0 false accepts**.

### Strict Ecosystem Corpus Replay (`./build/lean4-conformance corpus --strict --no-cache`)

Replayed against live sibling ecosystem repositories (`keel@ef334eb`, `kova@8826b0f`, `taut@9b648632`, `wasmvm@60bf430`, including `keel`'s M5/M6/M7 +1,330 new theorems):

| Strict Ecosystem Corpus | Total Files | Result | Decls / Thms | Axiom Policy (`--strict`) |
|---|---:|---:|---:|---|
| **Workspace-58** *(Core-50 + Security-Eval-8)* | `58` | **`58 / 58` (`100.0%`)** | **`23,070` / `7,862`** *(+3,711 / +1,251 vs `L3-4`)* | `0` synthetic/custom/certified axioms (`19` std `Classical`/`Quot` entries) |
| **↳ Core Ecosystem-50** | `50` | **`50 / 50` (`100.0%`)** | **`22,214` / `7,516`** | `0` synthetic/custom/certified axioms (`19` std `Classical`/`Quot` entries) |
| **↳ Security-Eval-8** | `8` | **`8 / 8` (`100.0%`)** | **`856` / `346`** | **`0` axioms (`axiom_entries=0`)** |

---

## 2. Stage Distribution Shift & Remaining Failure Cluster Pareto (`tests/elab`, `3,399` Files)

### Stage Shift (`0e4aafd` → `L3-5`)

| Stage | Before (`0e4aafd` / `L3-4`) | After (`L3-5`) | Shift & Root-Cause Interpretation |
|---|---:|---:|---|
| **`PASS`** | `602` (`543` `decls>0`) | **`768` (`695` `decls>0`)** | **`+166` (`+27.6%`), `decls>0`: `+152` (`+28.0%`), `0` false accepts, `0` lost** |
| **`FrontLexError`** | `251` | **`244`** | **`-7`** — list operators `<+`, `<+:`, `<:+`, `<:+:` & custom Unicode ops |
| **`FrontParseError`** | `1,622` | **`1,036`** | **`-586` (`-36.1%`)** — `#guard_msgs`, `#with_exporting`, `#print sig\|instances\|equations\|prefix`, `deriving @[expose]`, `unless`, `grind -funCC`, `s@h:pat`, `let rec` `termination_by`, declared universe levels |
| **`FrontUnknownIdent`** | `236` | `449` | `+213` — newly-parsed `#guard_msgs` tests advancing past parsing into `Lean`/`MetaM`/`Std` resolution |
| **`FrontElabError`** | `156` | `231` | `+75` — newly-parsed tests advancing into elaboration |
| **`FrontTypeMismatch`** | `136` | `183` | `+47` — newly-parsed tests advancing into unification |
| **`FrontTacticError`** | `232` | `268` | `+36` — newly-parsed tests advancing into tactic search |
| **`FrontSorryRejected`** | `100` | `128` | `+28` — explicit `sorry` and `debug.byAsSorry true` tests fail closed cleanly |
| **`FrontKernelError`** | `25` | `33` | `+8` — newly-elaborated tests reaching strict kernel checks (**0 TCB touch**) |
| **`FrontAxiomViolation`** | `39` | `59` | `+20` — custom/classical/certified-axiom tests fail closed under `--strict` |

### Remaining Top Failure Clusters (`tests/elab`: `2,631` Failures; Pure L3 Core Slice: `749` Failures)

| Rank | All `tests/elab` Cluster (`2,631` fails) | Count | Pure L3 Core Slice Cluster (`749` fails) | Count |
|---:|---|---:|---|---:|
| 1 | `Parse: #guard_msgs expecting error/sorry` *(intentional fail-closed)* | `430` | `Tactic: grind failed to close goal` | `96` |
| 2 | `Lex: syntax quotation` *(macro/meta metaprogramming)* | `206` | `Parse: expected expression` | `25` |
| 3 | `Tactic: grind failed to close goal` | `117` | `Tactic: simp made no progress` | `19` |
| 4 | `Parse[top]: run_meta` *(Lean metaprogramming)* | `81` | `Elab[mvar]: unresolved metavariables` | `17` |
| 5 | `Parse[top]: elab` *(custom elaborators)* | `70` | `UnknownIdent: Std` *(Std library modules)* | `12` |
| 6 | `Sorry: explicit sorry term` *(intentional fail-closed)* | `69` | `TypeMismatch: cannot apply argument to non-function` | `8` |
| 7 | `Parse: expected expression` | `60` | `UnknownIdent: Async` *(async/UV runtime)* | `7` |
| 8 | `Sorry: sorry tactic` *(intentional fail-closed)* | `54` | `UnknownIdent: f` *(forward/mutual recursion & local defs)* | `7` |
| 9 | `Tactic: simp made no progress` | `33` | `Parse[tac]: sym` *(experimental `sym` tactic)* | `6` |
| 10 | `Elab[mvar]: unresolved metavariables` | `32` | `Tactic: bv_decide falsifiable / unsupported` | `11` |

---

## 3. Spec-Faithful `L3-5` Implementations Landed (Zero TCB Touch, Zero Synthetic Axioms)

1. **Modular Front-End Syntax & Strict Fail-Closed Command Handling (`lean_front/parser_l3_5.taut`, `lexer.taut`, `parser*.taut`)**:
   - Positive-only `#guard_msgs [(cfg)] in <cmd>` with fail-closed rejection of expected error/sorry docstrings (`error:`, `error(`, ``declaration uses `sorry` ``), error-filtering configs, `set_option debug.byAsSorry true`, and recursive `#eval` -> `#check` validation inside `DkScopedIn` (preventing false accepts on `tacticDocAllModule.lean` & `byAsSorry.lean`).
   - Extracted flat `lex_hash_cmd` helper in `lexer.taut` + `TokHashGuardMsgs`, `TokHashWithExporting`, list operators (`<+`, `<+:`, `<:+`, `<:+:`), and custom Unicode operator lexing.
   - `#with_exporting`, `#print sig|instances|equations|prefix|axioms`, `deriving @[expose]`, declared universe parameters (`Type x`, `Type max u (v + 1)`, `Sort imax u v`), `let rec` `termination_by`/`decreasing_by`, `s@h:pat`, `grind -funCC`, `as_aux_lemma => ...`, and standalone term-mode `unless cond do body` (desugaring to `Unit.unit`).
   - Fixed `do`-block `DsIf`/`DsIfLet`/`DsUnless` join-tuple wrapping (`eff_jm = None` when `br_muts.len() == 0`), eliminating 11 polymorphic `throw` `Elab[mvar]` failures.
2. **O(N) Large-Enum `DecidableEq`, Exact DAG Memoization & Elaborator Parity (`lean_front/elab_l3_5.taut`, `elab*.taut`)**:
   - **O(N)-size, O(N log N)-check-time 0-axiom balanced binary-tree `DecidableEq`** (`derive_decidable_eq_nullary_enum` / `build_enum_of_idx_tree`) for nullary enums with `> 16` constructors, eliminating the quadratic blowup on 290-constructor `654.lean` (2.1 GB / >900s timeout → **PASS in <1s, 0 axioms**).
   - **DAG-memoized `IntCache` walkers** on `expr_has_irreducible_def`, `expr_has_subexpr` (with O(1) `has_fvar` fast-skip), `has_unassigned_mvar` (with O(1) `has_mvar` fast-skip), `unfold_abbrevs`, and `grind_unfold_user_abbrevs` — eliminating exponential shared-DAG walks with zero false positives/negatives.
   - Lazy opened-namespace prelude resolution (`resolve_const_lazy_opened`, including `resolve_lean4_bv_compat` for `open BitVec; extractLsb'`), scoped `erased_simp_lemmas` across `section`/`namespace`/`end` (`"__scope_mark__"`), non-WF `where` self-call rewriting, and multi-parameter `Nat` auto-WF elaboration.
3. **0-Axiom Tactic, Simp, Indexed-`cases`, `bv_decide`, `grind` & Prelude Parity (`lean_front/tactic_grind_l3_5.taut`, `tactic_*.taut`, `prelude_l3_3_extra.taut`, `prelude_l3_4.taut`, `prelude/tautlin.lean`)**:
   - Ground 0-axiom `Eq.refl` simprocs for `BEq.beq`/`bne`, `Int.toNat`/`Char.toNat`, `UInt*.ofNatLT`, and `BitVec`/`UInt*` ground ops; `simp_name_is_erased` erasing `f.eq_*`/`f.eq_def`; `Prop = False|True` simp (`propext`-only); `simp only` non-`iff_true` conformance (`allow_ground` guard on `Iff a True -> a`); `dsimp` `Ok(prog)` + `TcFirst` fallthrough.
   - `cases h` on projected structure equalities (`1711.lean`) and `x + k = m` Nat offsets (`4219.lean`); `congr` + `dsimp at *` + `injections`; indexed-inductive `preserve_ctor_index_fvar_names` honoring right-aligned implicit/wildcard `inaccessible` slots (closing `KeelMetatheory.lean` `CdtReachDist`).
   - 0-axiom `bv_decide` on 1-ctor structures and `ite`/`dite` splits; 0-axiom `grind` structure eta (`grind_etaStruct`), `List.getElem?` Nat split, beta-chain propagation, and `grind -funCC`.
   - Spec-faithful 0-axiom prelude theorems: `Or.symm`, `Int.lt_irrefl`, `Int.lt_trans`, and official Lean 4.36.0 `Bool.not_eq_true` (`¬(b = true) ↔ b = false`) / `Bool.not_eq_false` (`¬(b = false) ↔ b = true`) in the default `simp` set.
4. **A-08 Release/CI Kova `-O3` Smoke Hardening (`.github/workflows/nightly-bin.yml`, `.github/workflows/ci.yml`, `tests/l3_5_lean436_expansion_test.taut`)**:
   - Hardened both Linux and macOS Kova `-O3` nightly and CI smoke gates to test the actual compiled `-O3` `taut-lean` binary on `#check`, `#print axioms`, `#eval`, invalid `#check` rejection, and `worker` inline-source verification (positive + fail-closed negative) prior to publishing any artifact.

---

## 4. Mandatory Verification, FTDD & Hygiene Gate Results

All builds, tests, lints, corpus replays, differential audits, and conformance scans were executed under `run_guarded.py --slots 2 --timeout 900 --max-threads 256 --max-procs 64 --max-rss-mb 4096 --nice 10`:

- **TCB Zero-Touch**: `git diff --stat main..HEAD -- formal_base formal_core lean_kernel` is **EMPTY (`0` lines touched)**.
- **Zero Unsafe & Zero Forbidden Artifacts**: `0 unsafe{}`, `0` `.c`/`.cpp`/`.py` outside `docs/research/`, `0` `.ndjson`/`.wasm`, `0` tracked `.tolean`.
- **`taut fmt --check .`**: **PASS (`0` diffs)**.
- **`lint_style --changed-since main --strict --deny-warnings --max-file-loc 1450 --dag-config arch_dag.txt .`** and full repo **`lint_style --max-file-loc 1450 --dag-config arch_dag.txt --deny-warnings .`**:
  - **`ARCH DAG PASS: 0 violation(s) across 7 package(s) (136 file(s))`**
  - **`STYLE LINT PASS: 0 violation(s) across 167 file(s)`**
  - **`OOP001/OOP002 PASS across 136 prod files`**
  - Max file LOC across the entire repo (including tests): **`1,448`** (`lean_front/parser_do.taut`, `<= 1,450`).
- **Static Formal Verification & Trust-Cone Audit (`taut check --warn-redundant-checks --trust-report cli/main.taut` & `--tests tests`)**:
  - **`2,682 / 2,682` (`100.0%`) CLI functions proved clean (`0` unproved, `0` TCB sites, `0` `W0451`–`W0454` warnings)**.
- **Lean 4.36.0 Formal Kernel Spec**:
  - `cd proofs/lean4 && lake build`: **PASS (`0 sorry`, all `V01`–`V10` verified)**
  - `./build/taut-lean verify-file --strict proofs/lean4/DefEqFragmentSpec.lean`: **`VERIFIED [lean4-native, mode=strict-zero-axiom] decls=93 thms=41 defs=44 inds=8 axioms=0 certified=0 transitive_axioms=['Quot.sound']`**
- **Kova `-O3` Standalone Binaries & A-08 Smoke Test**:
  - `build/taut-lean`: `2,657` fn(s), `47,677` proofs verified, **`VERIFIED [embedded-prelude-cache] lin=1108271B bv=2765940B axioms=0`**
  - `build/lean4-conformance`: `2,273` fn(s), `47,696` proofs verified
  - A-08 `-O3` CLI (`#check`, `#print axioms`, `#eval`, invalid `#check` rejection) + `worker` inline positive/negative smoke test: **PASS**
- **Full `taut-lean` Test Suite (`148` tests = `143` existing + `5` new `L3-5` FTDD positive & fail-closed negative-control tests in `tests/l3_5_lean436_expansion_test.taut`, `TAUT_LEAN_REQUIRE_EMBEDDED_PRELUDE=1`)**:
  - **Kova (`--backend kova`)**: **`148 / 148` PASSED** (`53,548` proofs verified, **`live=0`**)
  - **LLVM AOT (`--backend aot`)**: **`148 / 148` PASSED** (`53,548` proofs verified, **`live=0`**)
- **Strict Ecosystem Corpora**:
  - **Workspace-58**: **`58 / 58` (`100.0%`, `23,070` decls, `7,862` thms)**
  - **Core-50**: **`50 / 50` (`100.0%`, `22,214` decls, `7,516` thms)**
  - **Security-Eval-8**: **`8 / 8` (`100.0%`, `856` decls, `346` thms, `axiom_entries=0`)**
- **Official `lean v4.36.0` Zero-False-Accept Audit**:
  - **`768 / 768` (`100.0%`) passing `tests/elab` files (`590 / 590` Pure L3 Core Slice; `166 / 166` newly passing vs `0e4aafd`) verified with `0` false accepts, `0` crashes, `0` timeouts**.
