# `L3-6` Official Lean 4.36.0 `tests/elab` Conformance Past `1,000 / 3,399` (`768 → 1,002`, `0` False Accepts, `0` TCB Edits)

- **Target Reference Toolchain**: `leanprover/lean4@v4.36.0` (`arm64-apple-darwin24.6.0`)
- **Base Commit**: `623ef7ecbd003dd36a31b8783271ad312fbeaa6e` (`L3-5`)
- **Work Branch**: `feat/l3-6-lean436-elab-1000`
- **TCB Isolation Guarantee**: **`0` lines touched** in `formal_base/`, `formal_core/`, or `lean_kernel/` (`git diff --stat 623ef7e..HEAD -- formal_base formal_core lean_kernel` is empty). All work lives strictly in `lean_front/`, `lean_meta/`, `tests/`, `docs/l3-6-lean436-expansion-progress.md`, and `README.md`.

---

## 1. Headline Before (`623ef7e` / `L3-5`) → After (`L3-6`) Metrics

### Official Lean 4.36.0 `tests/elab` Conformance (`3,399` Files, `--strict`)

All **3,399** `.lean` files in official Lean `v4.36.0` `tests/elab` were evaluated end-to-end under strict zero-axiom mode (`0` crashes, `0` false accepts), and **100%** of the **`+233`** newly passing files (vs our `623ef7e` baseline sweep of `769 / 3,399`; `+234` vs `L3-5`'s `768 / 3,399`) were differentially cross-checked directly against official `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`:

| Official Lean 4.36.0 Slice | Total Files | Before (`L3-5` / `623ef7e` Base) | After (`L3-6`) | Delta (`%` Gain) | Official `lean v4.36.0` Oracle |
|---|---:|---:|---:|---:|---|
| **All `tests/elab`** | `3,399` | `768` (`22.59%`, `decls>0=695`) *(base run: `769`, `decls>0=697`)* | **`1,002` (`29.48%`) (`920` `decls>0` / `82` `=0`)** | **`+234` vs `L3-5` (`+30.5%`) / `+233` vs base (`-0` lost)**; `decls>0`: **`+225` vs `L3-5` (`+32.4%`)** | **`233 / 233` (`100%`) confirmed valid, `0` false accepts** |
| **↳ Pure L3 Core Slice** *(excl. `import Lean`, `#guard_msgs`, `sorry`, `syntax`/`macro`/`elab`/`notation`)* | `1,343` | `589` (`43.86%`, `decls>0=543`) | **`759` (`56.52%`) (`710` `decls>0` / `49` `=0`)** | **`+170` (`+28.9%`, `-0` lost)**; `decls>0`: **`+167` (`+30.8%`)** | **`100%` valid, `0` false accepts** |

- **Total Verified Declarations & Theorems across `tests/elab`**:
  - Declarations: **`2,891`** (`L3-5`, `2,949` base) → **`3,924`** (**`+1,033` / `+35.7%` vs `L3-5`**, `+975` vs base)
  - Theorems: **`1,068`** (`L3-5`, `1,098` base) → **`1,663`** (**`+595` / `+55.7%` vs `L3-5`**, `+565` vs base)
- **Zero Regressions**: `0` files lost relative to the `623ef7e` baseline (`+233 gained, -0 lost`), `0` crashes (`3` newly-deep files hit the 25s sweep cap: `ack.lean`, `bv_popcount.lean`, `grind_intmodule_eq_prop.lean`).

### Strict Ecosystem Corpus Replay (`./build/lean4-conformance corpus --strict --no-cache`)

Replayed against live sibling ecosystem repositories (including all latest Dec 26 metatheory additions in `taut`, `kova`, `carve`, `pivot`, `keel`, and `wasmvm`):

| Strict Ecosystem Corpus | Total Files | Result | Decls / Thms | Axiom Policy (`--strict`) |
|---|---:|---:|---:|---|
| **Workspace-58** *(Core-50 + Security-Eval-8)* | `58` | **`58 / 58` (`100.0%`)** | **`23,443` / `8,080`** *(+373 / +218 vs `L3-5`)* | `0` synthetic/custom/certified axioms (`22` std `Classical`/`Quot` entries) |
| **↳ Core Ecosystem-50** | `50` | **`50 / 50` (`100.0%`)** | **`22,587` / `7,734`** | `0` synthetic/custom/certified axioms (`22` std `Classical`/`Quot` entries) |
| **↳ Security-Eval-8** | `8` | **`8 / 8` (`100.0%`)** | **`856` / `346`** | **`0` axioms (`axiom_entries=0`)** |

---

## 2. Stage Distribution Shift & Remaining Failure Cluster Pareto (`tests/elab`, `3,399` Files)

### Stage Shift (`623ef7e` Base → `L3-6`)

| Stage | Before (`623ef7e` Base) | After (`L3-6`) | Shift |
|---|---:|---:|---:|
| **`PASS`** | `769` (`697` `decls>0`) | **`1,002` (`920` `decls>0`)** | **`+233` (`-0` lost, `0` false accepts)** |
| **`FrontLexError`** | `244` | **`216`** | **`-28`** |
| **`FrontParseError`** | `1,036` | **`993`** | **`-43`** |
| **`FrontUnknownIdent`** | `449` | **`385`** | **`-64`** |
| **`FrontElabError`** | `233` | **`198`** | **`-35`** |
| **`FrontTypeMismatch`** | `181` | **`178`** | **`-3`** |
| **`FrontTacticError`** | `268` | **`211`** | **`-57`** |
| **`FrontSorryRejected`** | `128` | `131` | `+3` *(newly-parsed `sorry` tests fail closed)* |
| **`FrontKernelError`** | `32` | **`21`** | **`-11`** *(zero TCB edits)* |
| **`FrontAxiomViolation`** | `59` | `61` | `+2` *(custom/certified axiom tests fail closed)* |
| **`TIMEOUT` (>25s)** | `0` | `3` | `+3` *(`ack`, `bv_popcount`, `grind_intmodule_eq_prop`)* |

### Remaining Top Failure Clusters (`tests/elab`: `2,397` Fails; Pure L3 Core Slice: `584` Fails)

| Rank | All `tests/elab` Cluster (`2,397` fails) | Count | Pure L3 Core Slice Cluster (`584` fails) | Count |
|---:|---|---:|---|---:|
| 1 | `Parse: #guard_msgs expecting error/sorry` *(intentional fail-closed)* | `437` | `Tactic: grind failed to close goal` | `69` |
| 2 | `Lex: syntax quotation` *(macro/meta metaprogramming)* | `206` | `Elab: unresolved metavariables` | `15` |
| 3 | `Tactic: grind failed to close goal` | `89` | `Tactic: simp made no progress` | `14` |
| 4 | `Parse: run_meta` *(Lean metaprogramming)* | `82` | `TypeMismatch: Eq unification failed` | `10` |
| 5 | `Sorry: explicit sorry` *(intentional fail-closed)* | `74` | `TypeMismatch: cannot apply argument to non-function` | `10` |
| 6 | `Parse: elab` *(custom elaborators)* | `70` | `UnknownIdent: Std` *(Std library modules)* | `10` |
| 7 | `Sorry: sorry tactic` *(intentional fail-closed)* | `56` | `TypeMismatch: got Nat expected ...` | `9` |
| 8 | `Elab: unresolved metavariables` | `38` | `Parse: expected expression (got ⦃)` *(strict implicit binders)* | `8` |
| 9 | `Parse: expected expression (got ⦃)` | `36` | `TypeMismatch: got Sort(...) expected ...` | `7` |
| 10 | `UnknownIdent: MetaM` *(Lean metaprogramming)* | `28` | `UnknownIdent: Async` *(async/UV runtime)* | `7` |

---

## 3. Spec-Faithful `L3-6` Capabilities Landed (Zero TCB Touch, Zero `unsafe{}`)

1. **General Lean 4.36.0 Surface Syntax, Lexer & Parser (`lean_front/parser_l3_6.taut`, `lexer.taut`, `parser*.taut`)**:
   - Extended command, binder, term, and tactic syntax: `#check_failure` / `#guard_msgs` hygiene, `grind` option modifiers (`+ring`, `+lia`, `+splits`, `+locals`, `+contextual`, `-beta`, etc.), `simp` option configs (`+arith`, `+decide`, `-decide`, `config := { ... }`, `discharger := ...`), `show_term`, `ac_rfl`, `rcases`/`obtain`/`rintro` extensions, `next` single-goal focusing, `repeat`/`repeat'` worklist parity, and Unicode operator coverage.
2. **Bidirectional Elaboration, Deriving & Well-Founded Recursion (`lean_front/elab_l3_6.taut`, `elab_l3_6_b.taut`, `elab_derive_l3_6*.taut`, `elab_wf_l3_6.taut`, `elab_ops.taut`, `lean_meta/unify.taut`)**:
   - Parameterized `deriving Repr` / `BEq` / `DecidableEq` / `Inhabited` / `Ord` / `Hashable` (with fail-closed name-collision detection for pre-existing non-`Repr` declarations).
   - Polymorphic `max`/`min` and `TmNatLit` deferred argument elaboration (`max 0 (len_arr - k)` on `Int` without premature `Nat` defaulting).
   - Guarded mvar-free `Nat.pow` WHNF folding in `lean_meta/unify.taut` (never prematurely folding `2 ^ 32` when unifying against `Nat.pow ?a ?b`).
   - Exact structural/WF recursion elaboration and `where` clause handling.
3. **0-Axiom `grind`, `simp`, `omega`, `bv_omega`, `conv`, `calc` & `unfold`/`dsimp` Semantics (`lean_front/tactic_grind_l3_6{,_b,_c,_d}.taut`, `tactic_simp*.taut`, `tactic_omega*.taut`, `tactic_combinators.taut`, `tactic_calc.taut`, `tactic_conv.taut`, `tactic_rw_ext.taut`, `lean_meta/tactic_grind_ac.taut`)**:
   - **0-axiom `grind` expansion**: CommRing / linear-integer / BitVec / Array / List / Fin / Option / Prod / Bool / Prop / HEq / division / `getElem` / AC / congruence-closure engines, universe-accurate `Prod.mk` injection (`ua + 1`, `ub + 1`), scoped `Eq.symm` & dependent `cases` guards, and `assert_fin_isLt` symbolic bounds.
   - **0-axiom `simp` / `dsimp` / `unfold` / `simpa` precision**:
     - Double-`Decidable.rec.{0}` `dite` condition congruence (`ifcongr.lean`), `Nat.add`/`Nat.succ` constant-offset definitional equality (`implicitRflProofs.lean`), `dsimp` definitional `@[simp]` rfl lemmas, `#check_simp !~>` structural `front_expr_eq` comparison (eliminating `ExprArena` dedup-eviction false positives), and `reduce_proj_def_head` transparency (`Prod` destructuring vs user-struct `HintAbbrev` in `simp_proj_transparency_issue.lean`).
     - Exact Lean 4 distinction between strictly 1-step pre-order `unfold` (preserving inner recursive calls in `LeafMcRefinement.lean`) and fixed-point `dsimp only [f]` (reducing `ringModelRun q [v]` in `KeelMetatheory.lean`), plus `BitVec.ofNat` ground `rw` auto-`rfl` (`KovaMetatheory.lean`).
   - **0-axiom `omega` / `bv_omega` / `calc` fixes**:
     - Fixed `seen_hyp_tys` in `OmegaProofSynth` so distinct `BitVec`/`Fin`/`Subtype` data variables sharing the same type ALL receive their `.isLt`/`.property` bounds (`KovaMetatheory.lean:1354`).
     - Added 0-axiom recursive `bool_eq_to_prop_iff` bridge in `omega` across `decide`, `Bool.and`, `Bool.or`, `Bool.not` (`CarveMetatheory.lean:2165`).
     - Skipped universally quantified `ForallE` hypotheses in `bv_omega` hyp-unfolding (eliminating exponential `simp_one_hyp` blowup on `hSplit16` in `KovaMetatheory.lean`).
     - Fixed mixed `<`/`≤` transitivity in `tac_calc` on `Nat.lt` goals (`KovaMetatheory.lean:5355`).
4. **0-Axiom Standard Prelude Additions (`lean_front/prelude_l3_6{,_b,_c}.taut`, `prelude_ops.taut`, `prelude_bv_ext.taut`, `prelude/{bv_nat,bv,int,lin,tautlin}.lean`)**:
   - Exact Lean 4.36.0 `Std.HashMap`/`Std.DHashMap`/`Std.TreeMap`/`Std.HashSet`/`Std.TreeSet`/`Array`/`Rat`/`Format` algebraic and container primitives, 0-axiom `Nat.and_zero`, `Nat.zero_and`, `Nat.and_assoc`, `BitVec.neg_add` (`-(x + y) = -x - y`), and `Int.one_mul`/`Int.mul_one` in default `@[simp]`.

---

## 4. Mandatory Verification, FTDD & Hygiene Gate Results

All heavy commands were executed under `run_guarded.py --slots 2 --timeout 900 --max-threads 256 --max-procs 64 --max-rss-mb 4096 --nice 10`:

- **TCB Zero-Touch**: `git diff --stat 623ef7e -- formal_base formal_core lean_kernel` is **EMPTY (`0` lines touched)**.
- **Zero Unsafe & Zero Forbidden Artifacts**: `0 unsafe{}`, `0` tracked `.tolean`/`.wasm`/`.ndjson`.
- **`taut fmt --check .`**: **PASS (`0` diffs)**.
- **`lint_style`** (`v0.7.0`, `--max-file-loc 1450 --dag-config arch_dag.txt --deny-warnings`, both full repo and `--changed-since HEAD --strict`):
  - **`ARCH DAG PASS: 0 violation(s) across 7 package(s) (156 file(s))`**
  - **`STYLE LINT PASS: 0 violation(s) across 189 file(s)`**
  - Max non-test file LOC across the repo: **`1,447`** (`lean_front/tactic_simp_rules.taut`, `<= 1,450`).
- **Static Formal Verification & Trust-Cone Audit (`taut check --warn-redundant-checks --trust-report cli/main.taut` & `taut check --tests tests`)**:
  - **`2,886 / 2,886` (`100.0%`) CLI functions proved clean (`unproved=0`, `TCB Surface: 0 site(s) (0.0%) [unsafe=0, extern=0, trusted=0, assumed=0]`)**.
- **Clean From-Source Prelude Regen, Kova `-O3` Binaries & A-08 Smoke Gates**:
  - `./scripts/gen_prelude_tolean.sh --build build/taut-lean`: **`VERIFIED [embedded-prelude-cache] lin=1539152B bv=3175646B axioms=0`** (`2,878` fn(s), `60,598` proofs verified).
  - `build/lean4-conformance`: `2,486` fn(s), `60,613` proofs verified.
  - A-08 `-O3` CLI (`#check`, `#print axioms`, `#eval`, `#guard`, fail-closed invalid `#check` & `#guard`) + `worker` positive (`omega`) & fail-closed negative (`sorry`) smoke gates: **PASS**.
- **Lean 4.36.0 Formal Kernel Spec**:
  - `cd proofs/lean4 && lake build`: **PASS (`7/7` jobs, `0 sorry`, V01–V10 verified)**.
  - `./build/taut-lean verify-file --strict proofs/lean4/DefEqFragmentSpec.lean`: **`VERIFIED [lean4-native, mode=strict-zero-axiom] decls=93 thms=41 defs=44 inds=8 axioms=0`**.
- **Full `taut-lean` Test Suite (`159` tests = `154` existing + `5` new `L3-6` FTDD positive & fail-closed negative-control tests in `tests/l3_6_lean436_expansion_test.taut`, `TAUT_LEAN_REQUIRE_EMBEDDED_PRELUDE=1`)**:
  - **Kova (`--backend kova`)**: **`159 / 159` PASSED** (`66,895` proofs verified, **`live=0`**)
  - **LLVM AOT (`--backend aot`)**: **`159 / 159` PASSED** (`66,895` proofs verified, **`live=0`**)
- **Strict Ecosystem Corpora**:
  - **Workspace-58**: **`58 / 58` (`100.0%`, `23,443` decls, `8,080` thms)**
  - **Core-50**: **`50 / 50` (`100.0%`, `22,587` decls, `7,734` thms)**
  - **Security-Eval-8**: **`8 / 8` (`100.0%`, `856` decls, `346` thms, `axiom_entries=0`)**
- **Official `lean v4.36.0` Zero-False-Accept Audit**:
  - **`1,002 / 3,399` (`29.48%`, `920` `decls>0`, `3,924` decls, `1,663` thms; `759 / 1,343` / `56.52%` Pure L3 Core Slice; `233 / 233` newly passing files confirmed valid by `lean v4.36.0`, `0` false accepts, `0` lost vs baseline, `0` crashes)**.
