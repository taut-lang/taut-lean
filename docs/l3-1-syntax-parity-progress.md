# `L3-1` Official Lean 4.36.0 Syntax, `do`-Notation & Operator Parity Progress Report

- **Target Reference Toolchain**: `leanprover/lean4@v4.36.0` (`arm64-apple-darwin24.6.0`)
- **Base Commit**: `cf9f124` (`feat/kernel-cve-14576-72711-72844-hardening`, stacked on `L3-0` `637be8a`)
- **Work Branch**: `feat/l3-1-lean4-36-syntax-and-do-parity`
- **TCB Isolation Guarantee**: **`0` lines touched** in `formal_base/`, `formal_core/`, or `lean_kernel/`. All changes live strictly in `lean_front/`, `tests/l3_1_syntax_do_parity_test.taut`, and `docs/l3-1-syntax-parity-progress.md`.

---

## 1. Headline Before (`cf9f124` / `L3-0`) → After (`L3-1`) Pass-Rate Jump

All four official Lean 4.36.0 suites (**4,579** `.lean` files total) were scanned end-to-end with `./build/lean4-conformance scan` (O(1) CoW-isolated 0-axiom prelude per file, `0` timeouts, `0` crashes), and **100% (`137 / 137`)** of passing `tests/elab` files were cross-checked directly against official `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`:

| Official Lean 4.36.0 Suite | Total Files | Before `cf9f124` PASS (`decls>0` / `=0`) | After `L3-1` PASS (`decls>0` / `=0`) | Delta (`%` Gain) | `TIMEOUT` / `CRASH` | Official `lean v4.36.0` Cross-Check | Pure-Taut Scan Time |
|---|---:|---:|---:|---:|---:|---|---:|
| **`tests/elab`** *(upstream `tests/lean/run`)* | `3,399` | `87` (`2.56%`) (`71` / `16`) | **`137` (`4.03%`) (`106` / `31`)** | **`+50` (`+57.5%`)**; `decls>0`: **`+35` (`+49.3%`)** | `0` / `0` | **`137 / 137` (`100%`) exit 0 (`0` false accepts)**\* | `3.73 s` |
| **↳ Pure L3 Core Slice** *(excl. `import Lean`, `#guard_msgs`, `sorry`, `syntax`/`macro`/`elab`/`notation`)* | `1,338` *(baseline `1,340`)* | `84` (`6.27%`) (`70` / `14`) | **`125` (`9.34%`) (`99` / `26`)** | **`+41` (`+48.8%`)**; `decls>0`: **`+29` (`+41.4%`)** | `0` / `0` | **`125 / 125` (`100%`) exit 0 (`0` false accepts)** | — |
| **`src/lean/Init/**/*.lean`** | `667` | `95` (`14.24%`) (`5` / `90`) | **`96` (`14.39%`) (`6` / `90`)** | **`+1`** (`+1` real `decls>0` module, `-27` parse errs) | `0` / `0` | Installed official stdlib sources | `1.07 s` |
| **`src/lean/Std/**/*.lean`** | `498` | `78` (`15.66%`) (`4` / `74`) | **`79` (`15.86%`) (`5` / `74`)** | **`+1`** (`+1` real `decls>0` module, `-35` parse errs, `-87+` lex errs) | `0` / `0` | Installed official stdlib sources | `0.28 s` |
| **`tests/lean/**/*.lean`** *(`grind`/`sym`)* | `15` | `0` (`0.00%`) (`0` / `0`) | `0` (`0.00%`) (`0` / `0`) | `0` | `0` / `0` | Official `lean`: `6/15` | `0.05 s` |

\* *Note on `tests/elab/async_systems_info.lean` (`decls=0`, `#eval`-only)*: under `run_guarded.py --nice 10`, official `lean` fails with `EACCES` on `setPriority pid 3` because macOS disallows lowering nice priority from 10 to 3; executed directly without `--nice 10`, `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean tests/elab/async_systems_info.lean` exits `0`. All `106 / 106` `decls > 0` passing files exit `0` unconditionally under official `lean v4.36.0`. All `25 / 25` `L3-0` newly-passing files remain passing (`0` regressions).

### Newly Kernel-Verified Official `Init` & `Std` Modules (`decls > 0`, `axioms=[]`)

- **`Init` (`6` total `decls>0` modules, `+1`)**:
  - **NEW**: `Init/Data/Array/Set.lean` (`3` decls — uses `(i : @& Nat)`, `(h : i < xs.size := by get_elem_tactic)`, and `Array` `where` constructor!)
  - Retained: `Init/BinderNameHint.lean`, `Init/Data/OfScientific/Basic.lean`, `Init/Data/Slice/Basic.lean`, `Init/Grind/ToInt.lean`, `Init/LetFun.lean`.
- **`Std` (`5` total `decls>0` modules, `+1`)**:
  - **NEW**: `Std/Do/Internal/Ensures/Def.lean` (`4` decls!)
  - Retained: `Std/Http/Data/Body/Length.lean`, `Std/Http/Data/URI/Config.lean`, `Std/Sat/CNF/Literal.lean`, `Std/Tactic/BVDecide/Syntax.lean`.

### Stage Distribution Shift on `tests/elab` (`3,399` Files)

| Stage | Before (`cf9f124` / `L3-0`) | After (`L3-1`) | Shift & Root-Cause Interpretation |
|---|---:|---:|---|
| **`PASS`** | `87` (`71` `decls>0`) | **`137` (`106` `decls>0`)** | **`+50` (`+35` `decls>0`, `0` false accepts)** |
| **`FrontLexError`** | `781` | **`355`** | **`-426` (`-54.5%`)** — backtick names, `#[...]`, `<$>`, `<*>`, `>>=`, `>>`, `<|>`, `@&`, `∅`, `≍`, `•`, `⁻¹`, `⊆`, `⊑`, `≈`, `∪`, `∩`, `⊓`, `⊔`, `⟦...⟧` resolved (`205` remaining are fail-closed syntax quotations `` `( ... ) ``) |
| **`FrontParseError`** | `2,092` | `2,264` | `+172` net as `426` newly-lexed files progress into parser (`#guard_msgs` `738`, `grind` `272`, `in` `262`, `elab` `56`) |
| **`FrontUnknownIdent`** | `155` | `266` | `+111` newly-parsed files now reach name resolution (`IO` `40`, `α` `23`, stdlib imports) |
| **`FrontElabError`** | `75` | `100` | `+25` newly-parsed files reach elaboration |
| **`FrontTypeMismatch`** | `98` | `123` | `+25` newly-parsed files reach unification |
| **`FrontTacticError`** | `50` | `62` | `+12` newly-parsed files reach tactic proofs |
| **`FrontSorryRejected`** | `24` | `33` | `+9` explicit `sorry` files now parse & fail closed cleanly |
| **`FrontKernelError`** | `30` | `45` | `+15` files reach kernel checking (`UniverseError` `20`, `InvalidRecursor` `19`) |
| **`FrontAxiomViolation`** | `7` | `14` | `+7` custom `axiom` tests fail closed cleanly |

---

## 2. Spec-Faithful `L3-1` Implementations Landed (Zero TCB Touch, Zero Hacks)

1. **0-Axiom `L3-1` Prelude (`lean_front/prelude_l3.taut`, `prelude.taut`, `prelude_ops.taut`)**:
   - `Lean.Name` (`anonymous`, `str`, `num`, `mkSimple`, `beq`, `Inhabited`, `BEq`), `cast.{u}`, `HEq.{u}` (`HEq.refl`, `HEq.rfl`, `heq_of_eq`, `HEq.symm`, `HEq.trans`), explicit 1-arg `Eq.refl a` / `HEq.refl a`.
   - `Array.{u}` (`Array.mk`, `toList`, `List.toArray`, `empty`, `size`, `isEmpty`, `push`, `append`, `map`, `foldl`, `filterMap`, `getElem`, `getElem?`, `getElem!`, `instInhabitedArray`) + `Array` indexing (`arr[i]`, `arr[i]?`, `arr[i]!`) and `++` support.
   - Universe-polymorphic operator & monad hierarchy: `Zero`, `One`, `EmptyCollection`, `Inv`, `HasSubset`, `Union`, `Inter`, `Min`, `Max`, `HasEquiv`, `HSMul`, `OrElse`, `AndThen`, `HOrElse`, `HAndThen`, `Functor` (`map`, `mapRev`, `discard`), `Pure`, `Bind`, `Seq`, `SeqLeft`, `SeqRight`, `Applicative`, `Monad` (with 0-axiom `ofPureBind` default builders so `instance : Monad M where pure := ...; bind := ...` elaborates natively), `Id` (`HintRegular` so `DiscrTree` matches `Monad Id` while `whnf` reduces `Id α ≡ α`), `Id.run`, `Option`/`Except` `Monad` instances, `ForInStep`, `ForIn`, `List.forIn`, `instForInList`, `instForInArray`, plus homogeneous `Nat`/`Int` `Sub`/`Mul`/`Div`/`Mod` instances.
   - Lazy `ensure_quotient_prelude()` installing full `Equivalence`, `Setoid`, `Quotient`, `Quotient.mk`, `Quotient.mk'`, `Quotient.sound` on top of `ensure_quot_funext()` so non-quotient files remain strictly 0-axiom `[]`.
2. **Backtick Name Literals & Multi-Scrutinee String Patterns (`lexer.taut`, `parser.taut`, `parser_pat.taut`, `elab.taut`, `elab_pat.taut`, `elab_list_brecon.taut`)**:
   - Lexes & elaborates single-backtick `` `foo `` / `` `Foo.bar `` and double-backtick resolved `` ``foo `` (with `_root_.` prefix support in `resolve_const_name`) in both terms and patterns (failing closed on unknown constants and on syntax quotations `` `( ... ) ``).
   - Added `elab_match_multi_str_lits` so multi-segment `Lean.Name` pattern matching compiles cleanly to `Lean.Name.rec` + `String.decEq` `ite` chains.
3. **Core `do`-Notation Desugaring (`lean_front/parser_do.taut`, `parser.taut`)**:
   - Two-phase `DoArena` parser + desugarer supporting indented `do` and braced `do { ... }`, `let` / `let f x y := ...` / `let pat := ...`, `let mut` with type-checked `x := e` reassignment via `TautDo.assign`, `x ← e`, inline `(← e)` bind lifting, `if [h :] ... then ... [else ...]`, `if let`, `unless ... do`, `for pat in col do` (with mutable state tuple threading and early `return` via `Option R × S` + `ForInStep.done`/`yield`), `match [←] ... with`, `have`, and `return [e]`.
   - Added `stop_at_do` guard in `parse_app_tail` so `unless <cond> do` and `for x in <col> do` never greedily attach `do` to the condition/collection.
4. **Core Lean 4 Operators & Literals (`lexer.taut`, `parser.taut`, `parser_pat.taut`, `elab_forms.taut`, `elab_ops.taut`, `elab_sugar.taut`)**:
   - `#[...]` array literals (`Array.mk [...]`) & patterns, `<$>`, `<&>`, `<*>`, `<*`, `*>`, `>>=`, `>>`, `<|>`, `@&` borrow annotation, `∅`, `≍`, `•`, `⁻¹` (fixing `is_unicode_ident_cont` exclusion of `U+207A..U+207E` so `a⁻¹⁻¹` chains cleanly), `⊆`, `⊑`, `≈`, `∪`, `∩`, `⊓`, `⊔`, `⟦a⟧` (`Quotient.mk'`).
5. **Tactic Configs, Termination Clauses, Structural Syntax & Parser Progress Guards (`parser_tac.taut`, `parser_cmd.taut`, `elab_decl.taut`, `elab_where.taut`, `elab_pat_irref.taut`, `elab_rec.taut`, `tactic_simp_rules.taut`, `tactic_eval.taut`)**:
   - `@[simp]` user lemma collection (`user_simp_lemmas`), `simp (config := ...)`, `simp (disch := ...)`, `simp +arith`, `simp +decide`, `simp!`, `simp_wf` (`try simp`), `decreasing_tactic`, `get_elem_tactic`, `replace`, `specialize`, and braced `by { ... }`.
   - `termination_by k => ...` (peeling equation binders + generalizing `_wf_bound` in `collect_dep_locals`), `termination_by structural x [=> ...]`, and `decreasing_by <tac>` (executing user tactic fail-closed, never turning termination into axioms).
   - `let ⟨a, b⟩ := ...`, `def f ⟨a, b⟩ := ...`, bare unannotated decl binders `def f x y := ...`, `{ x := true, .. }` struct literals & named patterns (including multi-arm grouped matches and inherited `extends` parent structs), `structure` visibility modifiers (`private mk ::`, `private field : T`), column-1 `structure := (f : T)`, `where` field equation arms (`| pat => rhs`), standalone `deriving instance ... for ...` (supporting `_root_.` targets), and 0-axiom bodyless `opaque` via `Inhabited`/`PUnit`/`True`/`Pi` witness synthesis (failing closed on uninhabited types like `False`/`Empty`).
   - Fixed pre-existing infinite-loop bug on nested `intro ⟨⟨...⟩, ...⟩` discovered on official `Init/Grind/Ring/IntSolver.lean` (plus `.{...}` loop progress guard and `TokAt + TokLBracket` termination guard in `parse_app_tail`).

---

## 3. Updated Ranked Pareto Blockers for `L3-2` / `L3-3` / `L4`

| Rank | Remaining Root Cause | `tests/elab` | `Init` | `Std` | Next Milestone |
|---:|---|---:|---:|---:|---|
| 1 | `#guard_msgs` / `#guard` / `#guard_msgs in` diagnostic test harness | `1,030` (`738` + `262` `in` + `30`) | `0` | `0` | `L3-2` / `L4` |
| 2 | `grind` / `reset_grind_attrs` / `grind_pattern` / `cbv` tactics | `318+` (`272` + `28` + `18`) | `9+` | `0+` | `L3-3` |
| 3 | Syntax quotations `` `( ... ) `` & extensible `syntax`/`macro`/`elab`/`infix` | `282+` (`205` + `56` + `21`) | `44+` | `13+` | `L4` |
| 4 | Dependent pattern matching, HO unification (`TypeMismatch`) & inductive recursor universes (`Kernel[UniverseError]` / `InvalidRecursor`) | `162` (`123` + `20` + `19`) | `22` | `11` | `L3-2` |
| 5 | Missing prelude / `Init`/`Std` source imports (`IO`, `Iterator`, `Hashable`, `Ordering`, `Slice`, `Format`, `autoImplicit` on inductives) | `266` | `137` | `133` | `L3-2` / `L3-3` |
| 6 | Remaining surface syntax & tactics (`expected expression`, `fun_induction`, `case`, `trace_state`, `fail_if_success`, `match h : e with`, `at`-patterns `xs@(b::bs)`, `\` set-diff / `\`) | `250+` | `130+` | `120+` | `L3-2` / `L3-3` |

---

## 4. Mandatory Verification & Regression Gate Results

All heavy commands executed under `run_guarded.py --slots 2 --max-threads 256 --max-procs 64 --max-rss-mb 4096 --nice 10 --timeout 300`:

- **`taut fmt --check`** on all 25 modified/new `.taut` files: **PASS (`0` diffs)**
- **`lint_style --strict --deny-warnings --max-file-loc 1450 --dag-config arch_dag.txt .`**:
  - **`ARCH DAG PASS: 0 violation(s) across 7 package(s) (107 file(s))`**
  - **`STYLE LINT PASS: 0 violation(s) across 133 file(s)`**
  - Max non-test file LOC: **`1,233`** (`lean_front/elab_decl.taut`, well below `1,450 LOC`); **`0`** closed-enum `_ =>` wildcards; **`0`** lines touched in `formal_base/`, `formal_core/`, or `lean_kernel/`.
- **Builds & Embedded Prelude Cache**:
  - `build/taut-lean` (Kova `-O2`): `2,148` fn(s), `32,330` proofs verified, **`VERIFIED [embedded-prelude-cache] lin=786343B bv=2602373B axioms=0`**
  - `build/lean4-conformance` (Kova `-O2`): `1,761` fn(s), `32,346` proofs verified
- **Full `taut-lean` Test Suite (`129` tests = `125` existing + `4` new `L3-1` positive & negative-control suites in `tests/l3_1_syntax_do_parity_test.taut`)**:
  - **Kova**: **`129 / 129` PASSED** (`38,064` proofs verified, **`live=0`**)
  - **LLVM AOT**: **`129 / 129` PASSED** (`38,064` proofs verified, **`live=0`**)
- **Strict Ecosystem Corpus Replay (`./build/lean4-conformance corpus --strict --no-cache`)**:
  - **Workspace-56**: **`54 / 56` verified (`18,077` decls, `6,025` thms, `0` regressions vs `cf9f124`)**
  - **Core Ecosystem-50**: **`48 / 50` verified (`17,284` decls, `5,731` thms, `0` regressions vs `cf9f124` / `ec109fc`)**
- **Official `lean v4.36.0` Zero-False-Accept Audit**:
  - **`137 / 137` (`100%`) passing `tests/elab` files exit `0` under official `lean v4.36.0` (`0` false accepts, `0` crashes, `0` timeouts)**
