# `L3-0` Official Lean 4.36.0 Conformance Baseline & `Init`/`Std` Closure Report

- **Target Reference Toolchain**: `leanprover/lean4@v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, `arm64-apple-darwin24.6.0`, `lean4export 3.1.0`)
- **Hardened Baseline Commit**: `ec109fc` (`feat/rev3d-tcb-hardening-s049-and-dag`)
- **Work Branch**: `feat/l3-0-official-lean4-baseline` (Pure-Taut conformance harness `tools/lean4_conformance/main.taut` + spec-faithful `L3-0` frontend fixes; `formal_base/`, `formal_core/`, and `lean_kernel/` TCB untouched)
- **Official Test Suite Layout Note**: In `leanprover/lean4@v4.36.0`, the upstream test directory formerly named `tests/lean/run/` resides at `tests/elab/` (**3,399** `.lean` files), while `tests/lean/` holds **15** experimental `grind`/`sym` benchmarks (**3,414** test files total). Both directories plus all **667** `Init/**/*.lean` and **498** `Std/**/*.lean` official library sources (**4,579** `.lean` files total) were measured completely with `0` timeouts and `0` crashes.

---

## 1. Official `Init` + `Std` `.olean` Kernel Closure Replay (`L2` Independent Kernel)

Direct binary `.olean` compacted-region deserialization is not yet implemented (`L5` scope); kernel replay bridges the official installed `.olean` artifacts (`~/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean/`) through the toolchain's official `leanexport 3.1.0` NDJSON exporter into `./build/taut-lean check --threads 4 --verbose`.

### Exact Commands

```bash
LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
LEAN_LIB="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"

# Repeat for MOD in Init.Prelude Init Std:
LEAN_PATH="$LEAN_LIB" "$LEAN_BIN/leanexport" "$MOD" > "/tmp/lean436_${MOD}.ndjson"
./build/taut-lean check --strict --threads 4 --verbose "/tmp/lean436_${MOD}.ndjson"
./build/taut-lean check --allow-axiom sorryAx --threads 4 --verbose "/tmp/lean436_${MOD}.ndjson"
```

### Results (`lean_kernel/`, Kova `-O2`, `--threads 4`)

| Official `.olean` Closure | Export Size / NDJSON Records | Declarations Verified | Thms / Defs / Inds | Declared Axioms | `--strict` Policy | `--allow-axiom sorryAx` Replay | Wall Time (Parse + Check) | Peak RSS |
|---|---:|---:|---:|---|---|---|---|---:|
| **`Init.Prelude`** | `3.6 MB` / `65,406` | **`1,840 / 1,840` (`100%`)** | `161` / `1,536` / `126` | `Quot.sound`, `Classical.choice`, `sorryAx` | Correctly rejects `sorryAx` (`UnpermittedAxiom`) | **`VERIFIED` (`0` kernel errors)** | **`31 ms`** (`20ms` + `11ms`) | **`14.1 MB`** |
| **Full `Init`** | `332 MB` / `6,495,296` | **`58,547 / 58,547` (`100%`)** | `42,451` / `15,239` / `605` | `propext`, `Classical.choice`, `Quot.sound`, `sorryAx` | Correctly rejects `sorryAx` (`UnpermittedAxiom`) | **`VERIFIED` (`0` kernel errors)** | **`6.82 s`** (`1.59s` + `5.23s`) | **`890 MiB`** |
| **Full `Std`** *(includes all of `Init` + `Std`)* | `532 MB` / `10,123,010` | **`96,627 / 96,627` (`100%`)** | `68,728` / `26,532` / `1,022` | `propext`, `Classical.choice`, `Quot.sound`, `sorryAx` | Correctly rejects `sorryAx` (`UnpermittedAxiom`) | **`VERIFIED` (`0` kernel errors)** | **`10.65 s`** (`2.56s` + `8.08s`) | **`1,184 MiB`** |

**Key Empirical Conclusion (`L2` vs `L3`)**: `taut-lean`'s small-TCB `lean_kernel/` already independently typechecks **100.00% (`96,627 / 96,627` declarations, `68,728` theorems, `1,022` inductives, `10.12M` NDJSON records)** of the entire official Lean 4.36.0 `Init` + `Std` closure in `10.65s` with **zero kernel errors**. The entire remaining gap to `L3` compatibility lives strictly in the source frontend (`lean_front/` + `lean_meta/`).

---

## 2. Official Source Frontend Conformance Baseline (Before vs After `L3-0` Quick Fixes)

### Reproducible Pure-Taut Conformance Commands

```bash
# Build Pure-Taut conformance harness (respects arch_dag.txt Layer 5)
TAUT_BACKEND=kova TAUT_OPT=O2 ./scripts/gen_prelude_tolean.sh --build build/taut-lean
taut build --backend kova --opt O2 tools/lean4_conformance/main.taut -o build/lean4-conformance

# Scan official Lean 4.36.0 suites (O(1) CoW-isolated prelude per file, deterministic sorted walk)
./build/lean4-conformance scan --label "tests/elab-v4.36.0" --top 20 <lean4-v4.36.0>/tests/elab
./build/lean4-conformance scan --label "Init-v4.36.0" --top 20 "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean/Init"
./build/lean4-conformance scan --label "Std-v4.36.0" --top 20 "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean/Std"
./build/lean4-conformance scan --label "tests/lean-v4.36.0" --top 20 <lean4-v4.36.0>/tests/lean
```

### Headline Before → After Table (Default Compatible Mode, 5s Per-File Timeout Guard)

To avoid inflating pass counts with import-barrel files (`module; prelude; public import ...`) or `#eval`-only scripts, every pass count is split transparently into **`decls > 0`** (genuinely elaborated & kernel-checked declarations) and **`decls = 0`** (barrel / `#check` / `#eval`-only files).

| Official Lean 4.36.0 Suite | Total Files | Before `ec109fc` PASS (`decls>0` / `=0`) | After `L3-0` PASS (`decls>0` / `=0`) | Delta (`Lost`) | `TIMEOUT` / `CRASH` | Official `lean v4.36.0` Cross-Check | Pure-Taut Scan Time |
|---|---:|---:|---:|---:|---:|---|---:|
| **`tests/elab`** *(upstream `tests/lean/run`)* | `3,399` | `62` (`1.82%`) (`48` / `14`) | **`87` (`2.56%`) (`71` / `16`)** | **`+25` (`+40.3%`, `0` lost)** | `0` / `0` | **`87 / 87` (`100%`) exit 0 (`0` false accepts)**; official stratified 50-file sample: `48/50` (`96.0%`, `18.4s`) | `3.13 s` |
| **↳ Pure L3 Core Slice** *(excl. `import Lean`, `#guard_msgs`, `sorry`, `syntax`/`macro`/`elab`)* | `1,340` | `60` (`4.48%`) (`47` / `13`) | **`84` (`6.27%`) (`70` / `14`)** | **`+24` (`+40.0%`; `decls>0`: `+48.9%`)** | `0` / `0` | **`84 / 84` (`100%`) exit 0** | — |
| **`src/lean/Init/**/*.lean`** | `667` | `0` (`0.00%`) (`0` / `0`) | **`95` (`14.24%`) (`5` / `90`)** | **`+95`** (`+5` real decl modules) | `0` / `0` | Installed official stdlib sources | `0.79 s` |
| **`src/lean/Std/**/*.lean`** | `498` | `0` (`0.00%`) (`0` / `0`) | **`78` (`15.66%`) (`4` / `74`)** | **`+78`** (`+4` real decl modules) | `0` / `0` | Installed official stdlib sources | `0.17 s` |
| **`tests/lean/**/*.lean`** *(`grind`/`sym`)* | `15` | `0` (`0.00%`) (`0` / `0`) | `0` (`0.00%`) (`0` / `0`) | `0` | `0` / `0` | Official `lean`: `6/15` (`15.8s`) | `0.06 s` |

- **Real `decls > 0` official `Init` modules natively kernel-verified (`axioms=[]`)**: `Init/BinderNameHint.lean`, `Init/Data/OfScientific/Basic.lean`, `Init/Data/Slice/Basic.lean`, `Init/Grind/ToInt.lean`, `Init/LetFun.lean`.
- **Real `decls > 0` official `Std` modules natively kernel-verified (`axioms=[]`)**: `Std/Http/Data/Body/Length.lean`, `Std/Http/Data/URI/Config.lean`, `Std/Sat/CNF/Literal.lean`, `Std/Tactic/BVDecide/Syntax.lean`.
- **25 newly-passing official `tests/elab` files (all `25/25` confirmed exit 0 under official `lean v4.36.0`, `0` lost)**: `11322.lean`, `12025.lean`, `1389.lean`, `13929.lean`, `1850.lean`, `1954.lean`, `2835.lean`, `2862.lean`, `3229.lean`, `7096.lean`, `998.lean`, `WindowsNewlines.lean`, `bv_decide_import_module.lean`, `cacheIssue.lean`, `def4.lean`, `diamond1.lean`, `diamond11.lean`, `dsimp2.lean`, `externBoxing.lean`, `levelNamesInTacticMode.lean`, `nonrec.lean`, `simpIssue.lean`, `simpLoopBug.lean`, `state8.lean`, `univPolyEnum.lean`.

### Stage Distribution Shift on `tests/elab` (`3,399` Files)

| Stage | Before (`ec109fc`) | After (`L3-0`) | Notes |
|---|---:|---:|---|
| `PASS` | `62` (`48` `decls>0`) | **`87` (`71` `decls>0`)** | `+25` passed (`0` regressions, `0` false accepts) |
| `FrontLexError` | `913` | `781` | `-132` (`$`, `↦`, `⦃...⦄` resolved) |
| `FrontParseError` | `2,168` | `2,092` | `-76` (`example`, `module`, `in`, `:=` struct, unann binders resolved -> exposes deeper elab/tactic stages!) |
| `FrontUnknownIdent` | `89` | `155` | `+66` files now progress past parsing into name resolution |
| `FrontTypeMismatch` | `56` | `98` | `+42` files now progress past parsing into unification |
| `FrontElabError` | `45` | `75` | `+30` files now progress past parsing into elaboration |
| `FrontTacticError` | `24` | `50` | `+26` files now progress past parsing into tactic execution |
| `FrontKernelError` | `27` | `30` | `16` old `UniverseError`s resolved; new parsed files expose remaining `UniverseError` (`17`) & `InvalidRecursor` (`9`) |
| `FrontSorryRejected` | `10` | `24` | `+14` `sorry` tests now parse & fail closed cleanly |
| `FrontAxiomViolation` | `5` | `7` | `+2` custom `axiom` tests now fail closed cleanly |

### Feature Prevalence Inside `tests/elab` (`3,399` Files)

| Lean 4.36.0 Feature | Files | Share | Target Milestone |
|---|---:|---:|---|
| `#guard_msgs` diagnostic assertion harness (`552` expect `error:`) | `1,486` | `43.7%` | `L3-1` / `L4` |
| `do`-notation (`let mut`, `←`, monadic control flow) | `860` | `25.3%` | `L3-1` / `L3-2` |
| `import Lean` (compiler/meta/elaborator API tests) | `664` | `19.5%` | `L4` |
| Explicit `sorry` inside test | `465` | `13.7%` | Compatible-mode flag / expected warning |
| `module` header (Lean 4.36.0 module system) | `433` | `12.7%` | **`L3-0` (done)** |
| Custom `syntax`/`macro`/`elab`/`notation`/`infix` extensions | `374` | `11.0%` | `L3-1` / `L4` |
| `#eval`/`#reduce`-only runtime tests | `106` | `3.1%` | `L4` / `L5` |

---

## 3. Clean, Spec-Faithful `L3-0` Frontend Fixes Landed (Zero TCB Touch)

All changes landed strictly in `lean_front/` (`formal_base/`, `formal_core/`, `lean_kernel/` untouched; `0` closed-enum `_ =>` wildcards):

1. **`example` Declarations, Lean 4.36.0 `module` Headers & `<cmd> in <decl>` Scoping** (`lexer.taut`, `ast.taut`, `parser_cmd.taut`, `elab_decl.taut`):
   - `KwExample` / `DkExample`: elaborates anonymous declarations with fresh non-colliding `_example_<n>` identities, kernel-checked via `ks.check_thm` (for `Prop`) or opaque `ks.check_def` (for `Type u`) and audited for transitive axioms.
   - Contextual Lean 4.36.0 headers & modifiers (`module`, `prelude`, `public`, `meta`, `scoped`, `local`, `unsafe`, `nonrec`, `universes`, `variables`, `import all`, `open ... hiding/renaming`) preserving `local`/`public`/`module` as valid identifiers in terms/constructors.
   - `DkScopedIn`: `<open|set_option|attribute|universe|variable> in <decl>` pushes/pops a temporary `ScopeFrame` so scoped commands never leak to subsequent declarations.
2. **Core Lean 4 Lexer, Binder & Structure Syntax Parity** (`lexer.taut`, `parser.taut`, `parser_pat.taut`, `parser_cmd.taut`):
   - `↦` (`U+21A6`) -> `TokFatArrow`, `$` -> `TokLtPipe` (precedence 10, right-associative), `⦃...⦄` (`U+2983`/`U+2984`) -> `TokLStrictBrace`/`TokRStrictBrace` (`BinderInfo.StrictImplicit`).
   - Unannotated declaration binders `(x y)`, default values `(x : T := v)` / `(x := v)`, `instance (priority := N)`, `structure`/`class :=` with custom constructor `ctor ::`, parenthesized field groups `(a b : T)`, and parameterized fields `law (x : α) : P x` desugared to `TmForall`.
3. **Auto-Implicit Universe Parameters & `Sort _` / `Type _` / `Type (u + 1)`** (`parser.taut`, `elab.taut`, `elab_decl.taut`):
   - Parses `Type _`, `Sort _`, `Type u_1`, `Type (u + 1)`, `Sort (max u v)`, `Sort (imax u v)`.
   - Pre-collects auto-implicit universe parameters across declarations (`collect_decl_lparams_for`) and promotes unconstrained `Sort _`/`Type _` holes (`hole_lmvars`) to fresh universe parameters `u_1`, `u_2`, ... in `finalize_decl_expr`.
4. **Infinite-Loop / OOM Parser Bug Fix Discovered by Official `Init/Data/List/Zip.lean:209`** (`parser_tac.taut`, `tactic_match.taut`):
   - `parse_rpat_atom` and `parse_rcases_names` previously returned `Ok(...)` without advancing `self.pos` on unrecognized tokens (such as `-` clear pattern in `rintro ⟨_, -, rfl⟩`), causing unbounded memory growth (>4 GiB) in the `⟨...⟩` loop.
   - Added spec-faithful `-` clear pattern handling and fail-closed progress guards on all `⟨...⟩` `rpat` loops (`Init` sweep now finishes all `667` files in `790 ms` with `0` OOMs).

---

## 4. Ranked Root-Cause Pareto Tables for `L3-1`, `L3-2`, `L3-3` (Post-`L3-0` Ground Truth)

### 4.1 `L3-1` — Lexer, Parser, Surface Syntax & Macros

| Rank | Root Cause | `tests/elab` (All / Pure Core) | `Init` | `Std` | Representative Reproducer |
|---:|---|---:|---:|---:|---|
| 1 | `#guard_msgs` / `#guard` / `#check_simp` commands (`#guard_msgs` + `#guard_msgs in`) | `749` (`535` + `187` + `27`) / `42` | `0` | `0` | `tests/elab/10172.lean:30`, `10196.lean:13`, `8067.lean:1` |
| 2 | Backtick `` ` `` (name literals `` `foo ``, syntax quotations `` `( ... ) ``) | `530` / `0` | `44` | `11` | `tests/elab/10181.lean:14`, `Init/BinderPredicates.lean:43` |
| 3 | `do`-notation (`let`, `let mut`, `←`, `if` in `do` blocks) | `198` (`149` + `28` + `21`) / `88` | `14` | `15` | `tests/elab/1120.lean:2`, `Init/Data/List/Monadic.lean` |
| 4 | Functor/Monad/Array/Borrow ops (`<$>`, `<*>`, `>>=`, `#[...]`, `@&`) | `84+` / `25+` | `104` (`41` `&`, `26` `]`, `16` `$`, `16` `*`, `9` `>=`) | `36` | `Init/Conv.lean:41`, `Init/Control/Basic.lean:70`, `tests/elab/10078.lean:13` |
| 5 | Unicode math/logic tokens (`∅` U+2205, `⟦` U+27E6, `=ₛ` U+209B, `≍` U+224D, `⌜` U+231C, `•` U+2022, `⁻¹` U+207B, `⊑` U+2291, `⊆` U+2286) | `169` / `56` | `23` | `120` (`51` `∅`, `40` `⟦`, `12` `⊑`, `6` `⌜`, `6` `⊓`, `5` `ₛ`) | `Std/Data/DHashMap/Basic.lean:84`, `tests/elab/223.lean:10`, `3022.lean:7` |
| 6 | Tactic config args (`simp (disch := ...)`, `simp (config := ...)`) & `termination_by k => ...` | `93` (`50` + `43`) / `63` | `7` | `0` | `tests/elab/1184.lean:4`, `12386.lean:9` |
| 7 | Extensible `syntax`/`macro`/`elab`/`infix`/`notation` commands | `57+` / `0` | `25+` | `10+` | `tests/elab/10850.lean:13`, `casesAnyTypeIssue.lean:8` |
| 8 | Pattern/binder/command forms: `⟨...⟩` def patterns, `..` struct wildcards, standalone `deriving instance ... for ...`, `opaque` without body | `65+` / `30+` | `26` | `38` (`20` `⟨`, `9` `deriving`, `9` `|`) | `Std/Data/DHashMap/Internal/Defs.lean:190`, `Init/Data/PLift.lean:13`, `tests/elab/335.lean:4` |

### 4.2 `L3-2` — Elaborator, Typeclasses, Inductives & Universe Polymorphism

| Rank | Root Cause | `tests/elab` (All / Pure Core) | `Init` | `Std` | Representative Reproducer |
|---:|---|---:|---:|---:|---|
| 1 | Dependent pattern matching & HO unification `TypeMismatch` (indexed families, dependent motive refinement) | `98` / `89` | `8` | `5` | `tests/elab/1018.lean:6` (`Fam α → α`), `Init/Data/BitVec/BasicAux.lean:25` |
| 2 | Missing prelude declarations & `autoImplicit` in nested/body positions (`FrontUnknownIdent`) | `155` / `142` | `92` | `65` | `tests/elab/1098.lean:7`, `Init/Data/Iterators/...`, `Std/Data/DTreeMap/Iterator.lean:29` |
| 3 | Elaborator gaps: unresolved metavariables (`12`), dot-projection on non-inductive / typeclass receivers (`12`), instance synthesis failures | `75` / `69` | `12` | `3` | `tests/elab/282.lean:17`, `tests/elab/6043.lean:4` |
| 4 | Inductive constructor universe inference & nested/reflexive `IndBuilder` recursor shapes (`Kernel[UniverseError]` 17, `Kernel[InvalidRecursor]` 9) | `30` / `28` | `0` | `1` | `tests/elab/1441.lean`, `1674.lean`, `reflectiveIndPred.lean` |

### 4.3 `L3-3` — Tactics, Meta & Transitive `Init`/`Std` Source Closure

| Rank | Root Cause | `tests/elab` (All / Pure Core) | `Init` | `Std` | Representative Reproducer |
|---:|---|---:|---:|---:|---|
| 1 | `grind` / `reset_grind_attrs` / `grind_pattern` tactic & attributes | `239` (`211` + `28`) + `15` `tests/lean` | `4+` | `5+` | `tests/elab/exthashset_deceq.lean:18`, `grind_append_issue.lean:2` |
| 2 | Core tactics not yet implemented in `parser_tac`/`tactic_eval`: `trace_state` (`24`), `fun_induction` (`11`), `conv => congr` (`11`), `replace` (`8`), `case` (`5`), `simp!`, `decreasing_tactic`, `bv_decide` | `154+` / `90+` | `48` | `11` | `tests/elab/1024.lean:20`, `1027.lean:3`, `Init/Data/Array/Sort/Lemmas.lean:26` |
| 3 | Transitive `Init.*`/`Std.*` source-module import loading (currently skipped via `is_std_lean_import` in favor of the embedded 0-axiom prelude) | — | `667` DAG | `498` DAG | `Init/Data/List/Zip.lean` (`public import Init.Data.List.Lemmas`) |

---

## 5. Verification & Regression Gate Evidence

All heavy verification commands were executed under `run_guarded.py` (`--slots 2 --max-threads 256 --max-procs 64 --max-rss-mb 4096 --nice 10 --timeout 360`):

- **`taut fmt --check`** across all 11 modified/added `.taut` files: **PASS (0 diffs)**
- **`lint_style --strict --deny-warnings --max-file-loc 1450 --dag-config arch_dag.txt .`**:
  - `ARCH DAG PASS: 0 violation(s) across 7 package(s) (105 file(s))`
  - `STYLE LINT PASS: 0 violation(s) across 129 file(s)`
  - Max LOC of modified/added files: `1,051` (`lean_front/elab_decl.taut`, well under `1,450 LOC`); **`0` lines touched in `formal_base/`, `formal_core/`, or `lean_kernel/`**; **`0` closed-enum `_ =>` wildcards**; **`0` `.py`/`.c`/`.cpp` files committed**.
- **Build & embedded prelude verification**:
  - `build/taut-lean` (Kova `-O2`): `2,093` fn(s), `30,822` proofs verified, `VERIFIED [embedded-prelude-cache] lin=820347B bv=2605018B axioms=0`
  - `build/lean4-conformance` (Kova `-O2`, `tools/lean4_conformance/main.taut`): `1,706` fn(s), `30,838` proofs verified
- **Full `taut-lean` test suite (`121` tests = `117` existing + `4` new `L3-0` tests in `tests/l3_baseline_conformance_test.taut`)**:
  - **Kova**: **`121 / 121` PASSED** (`35,123` proofs verified, `live=0`)
  - **LLVM AOT**: **`121 / 121` PASSED** (`live=0`)
- **Strict Ecosystem Corpus Replay (`./build/lean4-conformance corpus --strict --no-cache`, 50 workspace `.lean` files)**:
  - **`48 / 50` verified (`17,284` decls, `5,731` theorems, `0` non-standard axioms — `41` files with `[]`, `7` files using only standard `propext`/`Classical.choice`/`Quot.sound`)** — **`0` regressions vs unmodified `ec109fc`**!
  - The 2 remaining files (`kova/proofs/lean4/KovaMetatheory.lean:3717` from post-S4 `kova` commit `e9ec124`, and `taut/packages/taut-compiler/verify/proofs/lean4/VerifyMetatheory.lean:507` from post-S4 `taut` commit `1ab70fc9` using `Nat.pow_le_pow_left`) were cross-checked against unmodified `ec109fc` and produce byte-for-byte identical pre-existing rejections.

