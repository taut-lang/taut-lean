# `L3-2` Official Lean 4.36.0 Elaborator, Unification, Scoped-In & Real Import Parity Progress Report

- **Target Reference Toolchain**: `leanprover/lean4@v4.36.0` (`arm64-apple-darwin24.6.0`)
- **Base Commit**: `ce67f1a` (`feat/l3-1-lean4-36-syntax-and-do-parity`)
- **Work Branch**: `feat/l3-2-elab-unif-and-imports`
- **TCB Isolation Guarantee**: **`0` lines touched** in `formal_base/`, `formal_core/`, or `lean_kernel/` (`git diff --stat ce67f1a..HEAD -- formal_base formal_core lean_kernel` is empty). All changes live strictly in `lean_meta/`, `lean_front/`, `tools/lean4_conformance/`, `tests/l3_2_elab_unif_imports_test.taut`, and `docs/l3-2-elab-unif-progress.md`.

---

## 1. Headline Before (`ce67f1a` / `L3-1`) → After (`L3-2`) Pass-Rate Jump

All four official Lean 4.36.0 suites (**4,579** `.lean` files total) were scanned end-to-end with `./build/lean4-conformance scan --strict` (O(1) CoW-isolated 0-axiom prelude per file, `0` timeouts, `0` crashes), and **100%** of passing `tests/elab` files (`274 / 274` in `lean4-conformance scan`, `275 / 275` in `taut-lean verify-file --strict`) were cross-checked directly against official `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`:

| Official Lean 4.36.0 Suite | Total Files | Before `ce67f1a` PASS (`decls>0` / `=0`) | After `L3-2` PASS (`decls>0` / `=0`) | Delta (`%` Gain) | `TIMEOUT` / `CRASH` | Official `lean v4.36.0` Cross-Check | Pure-Taut Scan Time |
|---|---:|---:|---:|---:|---:|---|---:|
| **`tests/elab`** *(upstream `tests/lean/run`)* | `3,399` | `137` (`4.03%`) (`106` / `31`) | **`274` (`8.06%`) (`229` / `45`)** *(275 / 230 via `verify-file`)* | **`+137` (`+100.0%` / 2.00x)**; `decls>0`: **`+123` (`+116.0%` / 2.16x)** | `0` / `0` | **`275 / 275` (`100%`) exit 0 (`0` false accepts)**\* | `5.61 s` |
| **↳ Pure L3 Core Slice** *(excl. `import Lean`, `#guard_msgs`, `sorry`, `syntax`/`macro`/`elab`/`notation`)* | `1,353` | `125` (`9.34%`) (`99` / `26`) | **`259` (`19.14%`) (`224` / `35`)** | **`+134` (`+107.2%` / 2.07x)**; `decls>0`: **`+125` (`+126.3%` / 2.26x)** | `0` / `0` | **`259 / 259` (`100%`) exit 0 (`0` false accepts)** | — |
| **`src/lean/Init/**/*.lean`** | `667` | `96` (`14.39%`) (`6` / `90`) | **`101` (`15.14%`) (`11` / `90`)** | **`+5`** (`decls>0`: **`+5`, `+83.3%`**, `31` decls checked) | `0` / `0` | Installed official stdlib sources | `3.14 s` |
| **`src/lean/Std/**/*.lean`** | `498` | `79` (`15.86%`) (`5` / `74`) | **`80` (`16.06%`) (`6` / `74`)** | **`+1`** (`decls>0`: **`+1`**, `15` decls checked) | `0` / `0` | Installed official stdlib sources | `1.54 s` |
| **`tests/lean/**/*.lean`** *(`grind`/`sym`)* | `15` | `0` (`0.00%`) (`0` / `0`) | `0` (`0.00%`) (`0` / `0`) | `0` | `0` / `0` | Official `lean`: `6/15` | `0.09 s` |

\* *Environment notes on 2 `#eval`-only (`decls=0`) files*: `async_systems_info.lean` requires direct execution without `--nice 10` (macOS disallows `setPriority` from nice 10 → 3) and exits `0`; `readDir.lean` requires `cwd=tests/elab` so its relative `#eval` fixture `readDir.lean.dir` resolves and exits `0`. All **`230 / 230` (`100%`)** `decls > 0` passing files exit `0` unconditionally under official `lean v4.36.0`.

### Newly Kernel-Verified Official `Init` & `Std` Modules (`decls > 0`, `axioms=[]`)

- **`Init` (`11` total `decls>0` modules, `+5` net / `+6` new)**:
  - **NEW (6)**: `Init/Control/Lawful/MonadLift/Basic.lean` (`2` decls), `Init/Data/Float/Model/Unpacked/Sign.lean` (`8` decls), `Init/Data/Option/Coe.lean` (`1` decl), `Init/Data/Subtype/OrderExtra.lean` (`1` decl), `Init/Data/Zero.lean` (`6` decls), `Init/Grind/Config.lean` (`7` decls).
  - Retained (5): `Init/BinderNameHint.lean`, `Init/Data/OfScientific/Basic.lean`, `Init/Data/Slice/Basic.lean`, `Init/Grind/ToInt.lean`, `Init/LetFun.lean` (`Init/Data/Array/Set.lean`'s `Array.set`/`Array.set!` moved into the 0-axiom prelude).
- **`Std` (`6` total `decls>0` modules, `+1`)**:
  - **NEW**: `Std/Protocol/H1/Error.lean` (`2` decls).
  - Retained (5): `Std/Do/Internal/Ensures/Def.lean`, `Std/Http/Data/Body/Length.lean`, `Std/Http/Data/URI/Config.lean`, `Std/Sat/CNF/Literal.lean`, `Std/Tactic/BVDecide/Syntax.lean`.

### Stage Distribution Shift on `tests/elab` (`3,399` Files)

| Stage | Before (`ce67f1a` / `L3-1`) | After (`L3-2`) | Shift & Root-Cause Interpretation |
|---|---:|---:|---|
| **`PASS`** | `137` (`106` `decls>0`) | **`274` (`229` `decls>0`)** | **`+137` (`+100.0%`), `decls>0`: `+123` (`+116.0%`), `0` false accepts** |
| **`FrontLexError`** | `355` | **`306`** | **`-49`** — `\`, `⊤`, `⊥`, `#v[`, `=ₛ`, `s!"..."` resolved |
| **`FrontParseError`** | `2,264` | **`2,072`** | **`-192`** — scoped `... in`, `at`-patterns, `match h : e with`, `do` `let pat ←/:= e \| fb`, `x matches`, `bif`, ASCII `.` bullet, `case`, `fail_if_success`, `#guard`/`#synth`/`#reduce`/`#exit` |
| **`FrontUnknownIdent`** | `266` | **`236`** | **`-30`** — `IO`/`BaseIO`/`EIO`/`IO.Ref`, `Ordering`/`Ord`, `Hashable`, `ToString`, `USize`/`Int8..ISize`, `ByteArray`, `Vector`, `Std.Range`, `Format`, `StateM`/`ReaderM`/`OptionT`, `autoImplicit` in `variable` & inductives |
| **`FrontElabError`** | `100` | `142` | `+42` newly-parsed files reach elaboration (`192` files cleared parse gate) |
| **`FrontTypeMismatch`** | `123` | `142` | `+19` newly-parsed files reach unification (curried HO prefix unif solved `StateM`/`OptionT`/etc.) |
| **`FrontTacticError`** | `62` | `120` | `+58` newly-parsed theorem files reach tactics (`simp`/`grind`/`cbv`) |
| **`FrontSorryRejected`** | `33` | `58` | `+25` explicit `sorry` files now parse & fail closed cleanly |
| **`FrontKernelError`** | `45` | **`21`** | **`-24` (`-53.3%`!)** — `casesOn`/`recOn`, `elab_forall` `ensure_sort_u`, `Type _` universe holes, reflexive/nested inductives fixed with **0 TCB touch** |
| **`FrontAxiomViolation`** | `14` | `28` | `+14` custom-axiom tests now parse & fail closed cleanly |

---

## 2. Spec-Faithful `L3-2` Implementations Landed (Zero TCB Touch, Zero Hacks)

1. **Scoped `... in <cmd>` & Surface Syntax (`lexer.taut`, `ast.taut`, `parser.taut`, `parser_cmd.taut`, `parser_do.taut`, `parser_pat.taut`, `parser_tac.taut`)**:
   - Uniform scoped `in` combinator (`DkScopedIn`) with strict scope rollback on `open [scoped] ... in`, `variable ... in`, `universe ... in`, `set_option ... in`, and `attribute [...] in`.
   - `match h : e with` (dependent equality generalization + `Eq.refl`), `xs@(b :: bs)` `at`-patterns (incl. indexed inductives), `..` wildcards, `do` `let <pat> ←/:= <expr> | <fallback>`, `x matches p1 | p2`, `bif c then t else e` (`cond`), interpolated strings `s!"..."` (incl. `{← expr}` lifts in `do`), `[a:b]`/`[:b]` `Std.Range` literals, `#v[...]` concrete-length `Vector` literals (`by rfl`), `\`/`⊤`/`⊥`, `Function.*` dot-notation (`f.comp g $ 10`), and fail-closed `#guard` / `#synth` / `#reduce` / `#exit` (evaluating `#guard` via kernel WHNF to `Bool.true`, failing closed on `false`/stuck).
2. **Elaborator, Unification, Inductives & 2-Step `Nat` `brecOn` (`lean_meta/unify.taut`, `elab_ind_helpers.taut`, `ind_builder_nested.taut`, `elab_derive.taut`, `elab_forms.taut`, `elab_list_brecon.taut`, `elab_match.taut`, `elab_pat.taut`, `elab_sugar.taut`)**:
   - Curried higher-order prefix unification in `lean_meta/unify.taut` (`?m ?σ =?= StateM Nat Nat` / `StateT σ m α` / `OptionT m α`).
   - Fixed `casesOn`/`recOn` `FVarId` lifetime in `ind_builder_nested.taut`, `elab_forall` `ensure_sort_u`, `Type _` universe holes (`Dorais1`), `autoImplicit` in both declaration headers and `variable` telescopes (fixing anonymous `_inst` collision on `variable [Hashable α] [DecidableEq α]`), and irrefutable leading-column skipping in `elab_match_multi_rec`.
   - Structure/class field defaults (`<Struct>._default_<field>`) with `has_fvar` dependency pruning (eliminating the `2^70` DAG blowup on `bigctor.lean` — now passes in `< 5 ms`!), nullary-first `deriving Inhabited` constructor selection, 0-axiom `deriving Ord`/`Hashable`/`Nonempty`, and 0-axiom 2-step `Nat` `brecOn` (`Nat.rec` on `Prod R R` giving definitional `rfl` on `0`, `1`, and symbolic `n + 2` in `def5.lean` / `def16.lean`).
3. **0-Axiom Core Prelude & Transactional Real `Init.*`/`Std.*` Source Imports (`prelude_l3_2.taut`, `prelude_l3_2_monads.taut`, `prelude_l3_2_ext.taut`, `stdlib_imports.taut`)**:
   - 100% kernel-verified 0-axiom prelude additions: `Eq.{subst, mp, mpr, ndrec, ndrecOn}`, `congrFun`/`congr`, `Function.{comp, const}`, `Subsingleton`, `Nonempty`, `SizeOf`, `Coe*`, `Ordering`/`Ord`, `UInt8..64`/`USize`/`Int8..ISize` arithmetic/bitwise/order ops, `Hashable`/`mixHash`, `ToString`, `SDiff`/`Top`/`Bot`, `cond`, `panic`/`panic!`/`unreachable!` (via `[Inhabited α]`), `Alternative`/`guard`, `MonadLift*`, `MonadState*`/`MonadReader*`/`MonadExcept*`, semireducible `StateT`/`StateM`/`ReaderT`/`ReaderM`/`ExceptT`/`OptionT`/`EStateM`/`EIO`/`BaseIO`/`IO` + `IO.Ref`, `LawfulFunctor`/`Applicative`/`Monad`, `ByteArray`, `Vector.{ofFn, zipWith, empty, map}`, `Std.Range` (`ForIn`), `Std.Format`, `List.forM`/`Array.forM`, and low-priority (`5`) container `BEq` fallbacks preserving `LawfulBEq` alignment.
   - `StdlibModCache` transactional pure-source `Init.*`/`Std.*` resolver with O(1) CoW rollback, verified transitive barrel preservation, canonicalized root sandboxing, and strict `--strict` axiom auditing (`0` unverified decls ever enter).
4. **Core Tactics & `Iff`-`rw` / `SimpCache.fuel` Hardening (`lean_meta/tactic.taut`, `tactic_l3_2.taut`, `tactic_conv.taut`, `tactic_simp.taut`, `tactic_simp_index.taut`, `tactic_simp_rules.taut`)**:
   - Implemented 0-axiom `fail_if_success` (strict fail-closed), `case`/`case'`, ASCII `.` bullet, `guard_target =`/`=ₛ`, `guard_hyp`, `infer_instance`, `injections`, `and_intros`, `nofun`, `rotate_left`, `false_or_by_contra`, `simp [*]`/`simp [-]`, `conv in <pat>`, and `induction/cases ... with <pre_tac> | ...`.
   - Added native 0-axiom goal-root `Iff` rewriting in `TacticState.rw` (`rw [Bool.eq_iff_iff]`) and a `SimpCache.fuel` (`2000`/round) termination guard preventing exponential non-terminating rewrite blowups (eliminating an `Abort trap: 6` discovered on `Std/Tactic/BVDecide/Normalize/Equal.lean`).

---

## 3. Updated Ranked Pareto Blockers for `L3-3` / `L4`

| Rank | Remaining Root Cause | `tests/elab` | `Init` | `Std` | Next Milestone |
|---:|---|---:|---:|---:|---|
| 1 | `#guard_msgs` / `#guard_msgs in` diagnostic test harness | `1,049` (`780` + `269` `in`) | `0` | `0` | `L4` |
| 2 | `grind` / `reset_grind_attrs` / `grind_pattern` / `cbv` / `sym` tactics | `342+` (`288` + `28` + `20` + `6`) | `13+` | `0+` | `L3-3` |
| 3 | Syntax quotations `` `( ... ) `` & extensible `syntax`/`macro`/`elab`/`infix` | `283+` (`205` + `58` + `20`) | `44+` | `13+` | `L4` |
| 4 | Universe-polymorphic `Add`/`Mul`/`BEq`/`LT`/`LE` (`Sort(u+1)` vs `Sort(1)`) & HO unification (`TypeMismatch` / `Elab[mvar]`) | `180` (`142` + `38`) | `30` | `25` | `L3-3` |
| 5 | `Init`/`Std` core types (`Iterator`, `Slice`, `UnpackedFloat`, `AIG`, `DHashMap.Raw`, `Async`) & `fun_induction`/`native_decide`/`simp` coverage | `236` + `120` tac | `139` + `18` `fun_ind` | `148` | `L3-3` |
| 6 | Remaining surface syntax (`*...n` Std ranges, `try ... catch` in `do`, `⦃...⦄` strict-implicit lambdas, `wp ⟦...⟧`, `U+231C` corner quotes) | `150+` | `80+` | `90+` | `L3-3` |

---

## 4. Mandatory Verification & Regression Gate Results

All heavy commands executed under `run_guarded.py --slots 2 --max-threads 256 --max-procs 64 --max-rss-mb 4096 --nice 10`:

- **TCB Zero-Touch**: `git diff --stat ce67f1a..HEAD -- formal_base formal_core lean_kernel` is **EMPTY (`0` lines touched)**.
- **`taut fmt --check`** on all 39 modified/new `.taut` files: **PASS (`0` diffs)**.
- **`lint_style --strict --deny-warnings --max-file-loc 1450 --dag-config arch_dag.txt .`**:
  - **`ARCH DAG PASS: 0 violation(s) across 7 package(s) (114 file(s))`**
  - **`STYLE LINT PASS: 0 violation(s) across 141 file(s)`**
  - Max non-test file LOC: **`1,386`** (`lean_front/parser.taut`, well below `1,450 LOC`); **`0`** closed-enum `_ =>` wildcards.
- **Builds & Embedded Prelude Cache**:
  - `build/taut-lean` (Kova `-O3`): `2,210` fn(s), `34,324` proofs verified, **`VERIFIED [embedded-prelude-cache] lin=784214B bv=2597201B axioms=0`**
  - `build/lean4-conformance` (Kova `-O2`): `1,824` fn(s), `34,341` proofs verified
- **Full `taut-lean` Test Suite (`134` tests = `129` existing + `5` new `L3-2` positive & negative-control suites in `tests/l3_2_elab_unif_imports_test.taut`)**:
  - **Kova**: **`134 / 134` PASSED** (`40,070` proofs verified, **`live=0`**)
  - **LLVM AOT (`--backend aot`)**: **`134 / 134` PASSED** (`40,070` proofs verified, **`live=0`**)
- **Strict Ecosystem Corpus Replay (`./build/lean4-conformance corpus --strict --no-cache`)**:
  - **Workspace-56**: **`54 / 56` verified (`18,077` decls, `6,025` thms, `0` regressions vs `ce67f1a`)**
  - **Core Ecosystem-50**: **`48 / 50` verified (`17,284` decls, `5,731` thms, `0` regressions vs `ce67f1a`)**
- **Official `lean v4.36.0` Zero-False-Accept Audit**:
  - **`275 / 275` (`100%`) passing `tests/elab` files (`274 / 274` in `lean4-conformance scan`, `259 / 259` in Pure L3 Core Slice) exit `0` under official `lean v4.36.0` (`0` false accepts, `0` crashes, `0` timeouts)**.
