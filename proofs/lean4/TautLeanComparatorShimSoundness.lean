/-!
# Default-ON `Comparator` Anti-Hijacking & Drop-In `leanchecker` Shim Soundness
(`proofs/lean4/TautLeanComparatorShimSoundness.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]` — ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`)
formal metatheory for `taut-lean#32`:

1. **Red-Formal Counterexamples FIRST (FTDD 4R)**:
   - Counterexample 1: Local `OfNat` hijacking (`local instance : OfNat Nat 1 where ofNat := 0`)
     makes a naive kernel-only checker accept `0 = 1` via `rfl`, while `Comparator` rejects
     the hijacked instance fail-closed (`.cmpHijackedOfNat`), alongside hijacked `Zero Nat`,
     `One Nat`, and `OfNat Int`.
   - Counterexample 2: Shadowed `Eq` / `Nat` / `OfNat` / `False` namespace forgery
     (`Evil.Eq`, `Fake.Nat`, `MyNS.OfNat.ofNat`, forged 3-param `Eq`, forged inhabited `False`)
     passes naive leaf-name comparison, rejected fail-closed by canonical-origin `Comparator`
     (`.cmpShadowedConstant`).
   - Counterexample 3: Universe-parameter weakening, binder-type weakening (`Nat -> Empty`),
     and vacuous premise injection (`∀ p : Prop, False → p`, `¬True → p`, `0 = 1 → p`)
     rejected fail-closed (`.cmpUniverseWeakening`, `.cmpBinderWeakening`, `.cmpVacuousPremise`),
     while legitimate negation `P → False` is NOT falsely flagged.
   - Counterexample 4: Unpermitted axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
     custom `axiom`), `unsafe` / `@[implemented_by]` taint, and tampered SHA-256 bundle digests
     rejected fail-closed (`.cmpAxiomViolation`, `.cmpUnsafeOrTaint`, `.cmpTamperedArtifact`).
   - Counterexample 5: Malformed `leanchecker` CLI inputs, path-traversal module names
     (`../evil`, `/etc/passwd`, `Foo/../Bar`, `Foo\Bar`, `Foo..Bar`), bad `.olean` magic header,
     and truncated/oversized `.olean` files rejected fail-closed with non-zero exit codes.
2. **Green-Formal Theorems**:
   - Canonical-signature alpha-equivalence (reflexivity, symmetry, transitivity) & idempotence.
   - `OfNat` numeral canonicality (`canonicalNumeral 0 ≠ canonicalNumeral 1`, injectivity,
     universal structural induction guaranteeing every `OfNat.ofNat Nat k inst` evaluates to `k`).
   - Axiom-set & allowlist monotonicity, standard-axiom closure, receipt framing injectivity,
     and tamper-evident Default-ON auditability (`--no-comparator` opt-out can NEVER masquerade
     as Comparator-verified).
   - Drop-in `leanchecker` shim module-name sanitization, safe relative-path mapping, `--fresh`
     cache isolation, exit-code preservation, and zero interference with native CLI subcommands.
-/

namespace TautLeanComparatorShimSoundness

-- =========================================================================
-- 1. Comparator Error Taxonomy, Protected Constant Origins & Statement AST
-- =========================================================================

/-- Closed error/verdict enum mirroring `lean_pkg/comparator.taut::ComparatorErrKind`. -/
inductive ComparatorErrKind where
  | cmpOk
  | cmpShadowedConstant
  | cmpHijackedOfNat
  | cmpSignatureMismatch
  | cmpUniverseWeakening
  | cmpBinderWeakening
  | cmpVacuousPremise
  | cmpAxiomViolation
  | cmpUnsafeOrTaint
  | cmpTamperedArtifact
  | cmpMissingTarget
  | cmpKernelRejected
  deriving DecidableEq, Repr

/-- Exact canonical Lean 4 kernel prelude core constant names. -/
def isCanonicalCoreName (nm : String) : Bool :=
  nm == "Eq" || nm == "Eq.refl" ||
  nm == "Nat" || nm == "Nat.zero" || nm == "Nat.succ" ||
  nm == "Int" || nm == "Int.ofNat" || nm == "Int.negSucc" ||
  nm == "OfNat" || nm == "OfNat.ofNat" || nm == "OfNat.mk" ||
  nm == "Zero" || nm == "Zero.zero" || nm == "Zero.mk" ||
  nm == "One" || nm == "One.one" || nm == "One.mk" ||
  nm == "True" || nm == "True.intro" || nm == "False"

/-- Pure kernel-reducible suffix check over `List Char` (zero opaque UTF-8 primitives). -/
def strEndsWith (s suf : String) : Bool :=
  s.toList.reverse.take suf.toList.length == suf.toList.reverse

/-- Pure kernel-reducible dot-splitter over `List Char`. -/
def splitCharsAux (sep : Char) (cur : List Char) : List Char → List (List Char)
  | [] => [cur.reverse]
  | c :: cs =>
      if c == sep then
        cur.reverse :: splitCharsAux sep [] cs
      else
        splitCharsAux sep (c :: cur) cs

def splitDotSegs (s : String) : List (List Char) :=
  splitCharsAux '.' [] s.toList

/-- Extracts the trailing leaf segment after the final `.` in a dotted Lean name. -/
def dottedLeaf (nm : String) : List Char :=
  match (splitDotSegs nm).reverse with
  | [] => nm.toList
  | h :: _ => h

/-- Protected suffix patterns that MUST NOT be shadowed under any foreign namespace. -/
def isShadowedProtectedConstant (nm : String) : Bool :=
  if isCanonicalCoreName nm then
    false
  else
    strEndsWith nm ".Eq" || strEndsWith nm ".Eq.refl" ||
    strEndsWith nm ".Nat" || strEndsWith nm ".Int" ||
    strEndsWith nm ".OfNat" || strEndsWith nm ".OfNat.ofNat" || strEndsWith nm ".OfNat.mk" ||
    strEndsWith nm ".Zero" || strEndsWith nm ".Zero.zero" ||
    strEndsWith nm ".One" || strEndsWith nm ".One.one" ||
    strEndsWith nm ".True" || strEndsWith nm ".False"

/-- Naive leaf-only comparator (RED-FORMAL baseline vulnerable to namespace forgery). -/
def naiveLeafNameEq (specName proofName : String) : Bool :=
  dottedLeaf specName == dottedLeaf proofName

/-- Inductive/definition origin metadata in a kernel environment. -/
structure KernelDeclMeta where
  name        : String
  isInductive : Bool
  levelArity  : Nat
  numParams   : Nat
  numIndices  : Nat
  ctors       : List String
  isUnsafe    : Bool
  deriving DecidableEq, Repr

/-- Canonical-origin check for top-level kernel prelude declarations (`Eq`, `Nat`, `False`, `True`, `Int`, `OfNat`, `Zero`, `One`). -/
def checkCanonicalDeclOrigin (d : KernelDeclMeta) : ComparatorErrKind :=
  if d.isUnsafe then
    .cmpUnsafeOrTaint
  else if d.name == "Eq" then
    if d.isInductive && d.levelArity == 1 && d.numParams == 2 && d.numIndices == 1 && d.ctors == ["Eq.refl"] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if d.name == "Nat" then
    if d.isInductive && d.levelArity == 0 && d.numParams == 0 && d.numIndices == 0 && d.ctors == ["Nat.zero", "Nat.succ"] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if d.name == "False" then
    if d.isInductive && d.levelArity == 0 && d.numParams == 0 && d.numIndices == 0 && d.ctors == [] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if d.name == "True" then
    if d.isInductive && d.levelArity == 0 && d.numParams == 0 && d.numIndices == 0 && d.ctors == ["True.intro"] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if d.name == "Int" then
    if d.isInductive && d.levelArity == 0 && d.numParams == 0 && d.numIndices == 0 && d.ctors == ["Int.ofNat", "Int.negSucc"] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if d.name == "OfNat" then
    if d.isInductive && d.levelArity == 1 && d.numParams == 2 && d.numIndices == 0 && d.ctors == ["OfNat.mk"] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if d.name == "Zero" then
    if d.isInductive && d.levelArity == 1 && d.numParams == 1 && d.numIndices == 0 && d.ctors == ["Zero.mk"] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if d.name == "One" then
    if d.isInductive && d.levelArity == 1 && d.numParams == 1 && d.numIndices == 0 && d.ctors == ["One.mk"] then
      .cmpOk
    else
      .cmpShadowedConstant
  else if isShadowedProtectedConstant d.name then
    .cmpShadowedConstant
  else
    .cmpOk

/-- Statement-level expression AST modeling kernel & S-expr representations. -/
inductive CExpr where
  | bvar (idx : Nat)
  | sort (u : Nat)
  | const (name : String) (us : List Nat)
  | app (fn : CExpr) (arg : CExpr)
  | forallE (binderName : String) (dom : CExpr) (body : CExpr)
  | lam (binderName : String) (dom : CExpr) (body : CExpr)
  | natLit (n : Nat)
  | ofNatApp (tyName : String) (num : Nat) (instName : String) (evalNat : Option Nat)
  | zeroApp (tyName : String) (instName : String) (evalNat : Option Nat)
  | oneApp (tyName : String) (instName : String) (evalNat : Option Nat)
  deriving DecidableEq, Repr

/-- Canonical natural numeral representation. -/
def canonicalNumeral (n : Nat) : CExpr := .natLit n

/-- Checks whether an `OfNat.ofNat` instance is canonical for `Nat` or `Int`. -/
def isCanonicalOfNatInst (tyName : String) (num : Nat) (instName : String) (evalNat : Option Nat) : Bool :=
  if tyName == "Nat" then
    (evalNat == some num) &&
    (instName == "instOfNatNat" ||
     (num == 0 && instName == "Zero.toOfNat0") ||
     (num == 1 && instName == "One.toOfNat1") ||
     instName == "OfNat.mk")
  else if tyName == "Int" then
    (evalNat == some num) &&
    (instName == "instOfNatInt" ||
     (num == 0 && instName == "Zero.toOfNat0") ||
     (num == 1 && instName == "One.toOfNat1") ||
     instName == "OfNat.mk")
  else
    !isShadowedProtectedConstant tyName && !isShadowedProtectedConstant instName

/-- Checks whether a `Zero.zero` instance is canonical for `Nat` or `Int`. -/
def isCanonicalZeroInst (tyName : String) (instName : String) (evalNat : Option Nat) : Bool :=
  if tyName == "Nat" then
    (evalNat == some 0) && (instName == "instZeroNat" || instName == "Zero.mk")
  else if tyName == "Int" then
    (evalNat == some 0) && (instName == "instZeroInt" || instName == "Zero.mk")
  else
    !isShadowedProtectedConstant tyName && !isShadowedProtectedConstant instName

/-- Checks whether a `One.one` instance is canonical for `Nat` or `Int`. -/
def isCanonicalOneInst (tyName : String) (instName : String) (evalNat : Option Nat) : Bool :=
  if tyName == "Nat" then
    (evalNat == some 1) && (instName == "instOneNat" || instName == "One.mk")
  else if tyName == "Int" then
    (evalNat == some 1) && (instName == "instOneInt" || instName == "One.mk")
  else
    !isShadowedProtectedConstant tyName && !isShadowedProtectedConstant instName

/-- Naive kernel reduction of a numeral expression (unconditionally trusts local `OfNat` instances). -/
def naiveEvalNumeral : CExpr → Option Nat
  | .natLit n => some n
  | .ofNatApp _ _ _ ev => ev
  | .zeroApp _ _ ev => ev
  | .oneApp _ _ ev => ev
  | _ => none

/-- Naive kernel `rfl` checker for `Eq ty lhs rhs` (RED-FORMAL baseline vulnerable to local `OfNat` hijack). -/
def naiveKernelRflCheck (lhs rhs : CExpr) : Bool :=
  match naiveEvalNumeral lhs, naiveEvalNumeral rhs with
  | some a, some b => a == b
  | _, _ => false

/-- Recursive canonical origin & `OfNat`/`Zero`/`One` anti-hijacking verifier. -/
def checkExprCanonical : CExpr → ComparatorErrKind
  | .bvar _ => .cmpOk
  | .sort _ => .cmpOk
  | .const nm _ =>
      if isShadowedProtectedConstant nm then .cmpShadowedConstant else .cmpOk
  | .app f a =>
      match checkExprCanonical f with
      | .cmpOk => checkExprCanonical a
      | err => err
  | .forallE _ d b =>
      match checkExprCanonical d with
      | .cmpOk => checkExprCanonical b
      | err => err
  | .lam _ d b =>
      match checkExprCanonical d with
      | .cmpOk => checkExprCanonical b
      | err => err
  | .natLit _ => .cmpOk
  | .ofNatApp ty num inst ev =>
      if isShadowedProtectedConstant ty || isShadowedProtectedConstant inst then
        .cmpShadowedConstant
      else if isCanonicalOfNatInst ty num inst ev then
        .cmpOk
      else
        .cmpHijackedOfNat
  | .zeroApp ty inst ev =>
      if isShadowedProtectedConstant ty || isShadowedProtectedConstant inst then
        .cmpShadowedConstant
      else if isCanonicalZeroInst ty inst ev then
        .cmpOk
      else
        .cmpHijackedOfNat
  | .oneApp ty inst ev =>
      if isShadowedProtectedConstant ty || isShadowedProtectedConstant inst then
        .cmpShadowedConstant
      else if isCanonicalOneInst ty inst ev then
        .cmpOk
      else
        .cmpHijackedOfNat

/-- Universal predicate: no subexpression references a shadowed protected constant. -/
def noShadowedConsts : CExpr → Prop
  | .bvar _ => True
  | .sort _ => True
  | .const nm _ => isShadowedProtectedConstant nm = false
  | .app f a => noShadowedConsts f ∧ noShadowedConsts a
  | .forallE _ d b => noShadowedConsts d ∧ noShadowedConsts b
  | .lam _ d b => noShadowedConsts d ∧ noShadowedConsts b
  | .natLit _ => True
  | .ofNatApp ty _ inst _ =>
      isShadowedProtectedConstant ty = false ∧ isShadowedProtectedConstant inst = false
  | .zeroApp ty inst _ =>
      isShadowedProtectedConstant ty = false ∧ isShadowedProtectedConstant inst = false
  | .oneApp ty inst _ =>
      isShadowedProtectedConstant ty = false ∧ isShadowedProtectedConstant inst = false

/-- Universal predicate: every `OfNat Nat k inst` inside an expression evaluates faithfully to `k`. -/
def allNatOfNatFaithful : CExpr → Prop
  | .bvar _ => True
  | .sort _ => True
  | .const _ _ => True
  | .app f a => allNatOfNatFaithful f ∧ allNatOfNatFaithful a
  | .forallE _ d b => allNatOfNatFaithful d ∧ allNatOfNatFaithful b
  | .lam _ d b => allNatOfNatFaithful d ∧ allNatOfNatFaithful b
  | .natLit _ => True
  | .ofNatApp ty num _ ev => ty = "Nat" → ev = some num
  | .zeroApp ty _ ev => ty = "Nat" → ev = some 0
  | .oneApp ty _ ev => ty = "Nat" → ev = some 1

-- =========================================================================
-- 2. Red-Formal Counterexamples 1 & 2 + Canonical Origin / OfNat Theorems
-- =========================================================================

/-- Helper constructing `Eq Nat lhs rhs`. -/
def mkEqNat (lhs rhs : CExpr) : CExpr :=
  .app (.app (.app (.const "Eq" [1]) (.const "Nat" [])) lhs) rhs

/-- RED-FORMAL COUNTEREXAMPLE 1a (`@superalesha` / `@davidmbudden` 10-line `0 = 1` attack):
    `local instance : OfNat Nat 1 where ofNat := 0` causes a naive kernel-only checker
    to accept `0 = 1` by `rfl`! -/
theorem thm_red_counterexample_local_ofnat_0_eq_1_passes_naive_kernel :
    naiveKernelRflCheck
      (.ofNatApp "Nat" 0 "instOfNatNat" (some 0))
      (.ofNatApp "Nat" 1 "localInstOfNatNat1" (some 0)) = true := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 1b: `Comparator` REJECTS the exact `0 = 1` local `OfNat` hijack
    fail-closed with `.cmpHijackedOfNat`! -/
theorem thm_red_counterexample_local_ofnat_0_eq_1_rejected_by_comparator :
    checkExprCanonical (mkEqNat
      (.ofNatApp "Nat" 0 "instOfNatNat" (some 0))
      (.ofNatApp "Nat" 1 "localInstOfNatNat1" (some 0))) = .cmpHijackedOfNat := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 1c: Even if attacker redefines `instOfNatNat` itself to map `1 -> 0`,
    `Comparator` still rejects fail-closed with `.cmpHijackedOfNat`! -/
theorem thm_red_counterexample_redefined_instOfNatNat_rejected :
    checkExprCanonical (mkEqNat
      (.ofNatApp "Nat" 0 "instOfNatNat" (some 0))
      (.ofNatApp "Nat" 1 "instOfNatNat" (some 0))) = .cmpHijackedOfNat := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 1d: Hijacked `local instance : Zero Nat := ⟨1⟩` rejected! -/
theorem thm_red_counterexample_hijacked_zero_instance_rejected :
    checkExprCanonical (mkEqNat
      (.zeroApp "Nat" "localInstZeroNat" (some 1))
      (.natLit 1)) = .cmpHijackedOfNat := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 1e: Hijacked `local instance : One Nat := ⟨0⟩` rejected! -/
theorem thm_red_counterexample_hijacked_one_instance_rejected :
    checkExprCanonical (mkEqNat
      (.natLit 0)
      (.oneApp "Nat" "localInstOneNat" (some 0))) = .cmpHijackedOfNat := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 1f: Hijacked `local instance : OfNat Int 1 := ⟨0⟩` rejected! -/
theorem thm_red_counterexample_hijacked_ofnat_int_rejected :
    checkExprCanonical (.ofNatApp "Int" 1 "localInstOfNatInt1" (some 0)) = .cmpHijackedOfNat := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2a: Shadowed `Evil.Eq` fools naive leaf-name comparison! -/
theorem thm_red_counterexample_shadowed_eq_passes_naive_leaf_check :
    naiveLeafNameEq "Eq" "Evil.Eq" = true := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2b: Canonical-origin `Comparator` rejects `Evil.Eq` fail-closed! -/
theorem thm_red_counterexample_shadowed_eq_rejected_by_comparator :
    checkExprCanonical (.app (.app (.app (.const "Evil.Eq" [1]) (.const "Nat" [])) (.natLit 0)) (.natLit 1))
      = .cmpShadowedConstant := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2c: Shadowed `Fake.Nat` rejected fail-closed! -/
theorem thm_red_counterexample_shadowed_nat_rejected_by_comparator :
    checkExprCanonical (.const "Fake.Nat" []) = .cmpShadowedConstant := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2d: Shadowed `MyNS.OfNat.ofNat` rejected fail-closed! -/
theorem thm_red_counterexample_shadowed_ofnat_rejected_by_comparator :
    checkExprCanonical (.const "MyNS.OfNat.ofNat" [0]) = .cmpShadowedConstant := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2e: Shadowed `False`/`True`/`Int`/`Zero`/`One` ALL rejected! -/
theorem thm_red_counterexample_shadowed_core_types_rejected :
    checkExprCanonical (.const "MyNS.False" []) = .cmpShadowedConstant ∧
    checkExprCanonical (.const "MyNS.True" []) = .cmpShadowedConstant ∧
    checkExprCanonical (.const "MyNS.Int" []) = .cmpShadowedConstant ∧
    checkExprCanonical (.const "MyNS.Zero" [0]) = .cmpShadowedConstant ∧
    checkExprCanonical (.const "MyNS.One" [0]) = .cmpShadowedConstant := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2f: Forged top-level `Eq` inductive (3 params, 0 indices) rejected! -/
theorem thm_red_counterexample_forged_eq_inductive_rejected :
    checkCanonicalDeclOrigin
      { name := "Eq", isInductive := true, levelArity := 1, numParams := 3, numIndices := 0,
        ctors := ["Eq.refl"], isUnsafe := false } = .cmpShadowedConstant := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2g: Forged inhabited `False` inductive (1 constructor) rejected! -/
theorem thm_red_counterexample_forged_inhabited_false_rejected :
    checkCanonicalDeclOrigin
      { name := "False", isInductive := true, levelArity := 0, numParams := 0, numIndices := 0,
        ctors := ["False.intro"], isUnsafe := false } = .cmpShadowedConstant := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2h: Forged 1-ctor `Nat` inductive rejected! -/
theorem thm_red_counterexample_forged_single_ctor_nat_rejected :
    checkCanonicalDeclOrigin
      { name := "Nat", isInductive := true, levelArity := 0, numParams := 0, numIndices := 0,
        ctors := ["Nat.zero"], isUnsafe := false } = .cmpShadowedConstant := by
  decide

theorem thm_canonical_numeral_zero_ne_one :
    canonicalNumeral 0 ≠ canonicalNumeral 1 := by
  intro h
  cases h

theorem thm_canonical_numeral_injective (m n : Nat) :
    canonicalNumeral m = canonicalNumeral n ↔ m = n := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    rfl

theorem thm_canonical_core_names_not_shadowed :
    isShadowedProtectedConstant "Eq" = false ∧
    isShadowedProtectedConstant "Nat" = false ∧
    isShadowedProtectedConstant "Int" = false ∧
    isShadowedProtectedConstant "OfNat" = false ∧
    isShadowedProtectedConstant "OfNat.ofNat" = false ∧
    isShadowedProtectedConstant "Zero" = false ∧
    isShadowedProtectedConstant "One" = false ∧
    isShadowedProtectedConstant "True" = false ∧
    isShadowedProtectedConstant "False" = false := by
  decide

theorem thm_canonical_decl_origins_accepted :
    checkCanonicalDeclOrigin { name := "Eq", isInductive := true, levelArity := 1, numParams := 2, numIndices := 1, ctors := ["Eq.refl"], isUnsafe := false } = .cmpOk ∧
    checkCanonicalDeclOrigin { name := "Nat", isInductive := true, levelArity := 0, numParams := 0, numIndices := 0, ctors := ["Nat.zero", "Nat.succ"], isUnsafe := false } = .cmpOk ∧
    checkCanonicalDeclOrigin { name := "False", isInductive := true, levelArity := 0, numParams := 0, numIndices := 0, ctors := [], isUnsafe := false } = .cmpOk ∧
    checkCanonicalDeclOrigin { name := "True", isInductive := true, levelArity := 0, numParams := 0, numIndices := 0, ctors := ["True.intro"], isUnsafe := false } = .cmpOk ∧
    checkCanonicalDeclOrigin { name := "Int", isInductive := true, levelArity := 0, numParams := 0, numIndices := 0, ctors := ["Int.ofNat", "Int.negSucc"], isUnsafe := false } = .cmpOk := by
  decide

theorem thm_canonical_ofnat_nat_accepted (k : Nat) :
    checkExprCanonical (.ofNatApp "Nat" k "instOfNatNat" (some k)) = .cmpOk := by
  have hsh1 : isShadowedProtectedConstant "Nat" = false := by decide
  have hsh2 : isShadowedProtectedConstant "instOfNatNat" = false := by decide
  simp [checkExprCanonical, hsh1, hsh2, isCanonicalOfNatInst]

theorem thm_checkExprCanonical_ofnat_nat_sound (k : Nat) (inst : String) (ev : Option Nat)
    (hok : checkExprCanonical (.ofNatApp "Nat" k inst ev) = .cmpOk) :
    ev = some k := by
  unfold checkExprCanonical at hok
  by_cases hsh : isShadowedProtectedConstant "Nat" || isShadowedProtectedConstant inst
  · simp [hsh] at hok
  · simp [hsh] at hok
    by_cases hc : isCanonicalOfNatInst "Nat" k inst ev
    · unfold isCanonicalOfNatInst at hc
      simp at hc
      exact hc.1
    · simp [hc] at hok

theorem thm_checkExprCanonical_app_subexpr_monotonic (f a : CExpr)
    (hbad : checkExprCanonical f ≠ .cmpOk ∨ checkExprCanonical a ≠ .cmpOk) :
    checkExprCanonical (.app f a) ≠ .cmpOk := by
  unfold checkExprCanonical
  cases hf : checkExprCanonical f with
  | cmpOk =>
      rcases hbad with hfbad | habad
      · exact False.elim (hfbad hf)
      · exact habad
  | _ => intro h; cases h

theorem thm_checkExprCanonical_forall_subexpr_monotonic (nm : String) (d b : CExpr)
    (hbad : checkExprCanonical d ≠ .cmpOk ∨ checkExprCanonical b ≠ .cmpOk) :
    checkExprCanonical (.forallE nm d b) ≠ .cmpOk := by
  unfold checkExprCanonical
  cases hd : checkExprCanonical d with
  | cmpOk =>
      rcases hbad with hdbad | hbbad
      · exact False.elim (hdbad hd)
      · exact hbbad
  | _ => intro h; cases h

theorem thm_checkExprCanonical_lam_subexpr_monotonic (nm : String) (d b : CExpr)
    (hbad : checkExprCanonical d ≠ .cmpOk ∨ checkExprCanonical b ≠ .cmpOk) :
    checkExprCanonical (.lam nm d b) ≠ .cmpOk := by
  unfold checkExprCanonical
  cases hd : checkExprCanonical d with
  | cmpOk =>
      rcases hbad with hdbad | hbbad
      · exact False.elim (hdbad hd)
      · exact hbbad
  | _ => intro h; cases h

/-- Master structural soundness: `checkExprCanonical e = .cmpOk` guarantees ZERO shadowed
    protected constants anywhere inside `e`. -/
theorem thm_checkExprCanonical_ok_no_shadowed_consts (e : CExpr)
    (hok : checkExprCanonical e = .cmpOk) :
    noShadowedConsts e := by
  induction e with
  | bvar _ => trivial
  | sort _ => trivial
  | const nm us =>
      unfold checkExprCanonical at hok
      unfold noShadowedConsts
      cases hsh : isShadowedProtectedConstant nm
      · rfl
      · rw [hsh] at hok; simp at hok
  | app f a ihf iha =>
      unfold checkExprCanonical at hok
      cases hf : checkExprCanonical f with
      | cmpOk =>
          rw [hf] at hok
          exact ⟨ihf hf, iha hok⟩
      | _ => rw [hf] at hok; cases hok
  | forallE nm d b ihd ihb =>
      unfold checkExprCanonical at hok
      cases hd : checkExprCanonical d with
      | cmpOk =>
          rw [hd] at hok
          exact ⟨ihd hd, ihb hok⟩
      | _ => rw [hd] at hok; cases hok
  | lam nm d b ihd ihb =>
      unfold checkExprCanonical at hok
      cases hd : checkExprCanonical d with
      | cmpOk =>
          rw [hd] at hok
          exact ⟨ihd hd, ihb hok⟩
      | _ => rw [hd] at hok; cases hok
  | natLit _ => trivial
  | ofNatApp ty num inst ev =>
      unfold checkExprCanonical at hok
      unfold noShadowedConsts
      cases h1 : isShadowedProtectedConstant ty <;> cases h2 : isShadowedProtectedConstant inst
      · exact ⟨rfl, rfl⟩
      · rw [h1, h2] at hok; simp at hok
      · rw [h1, h2] at hok; simp at hok
      · rw [h1, h2] at hok; simp at hok
  | zeroApp ty inst ev =>
      unfold checkExprCanonical at hok
      unfold noShadowedConsts
      cases h1 : isShadowedProtectedConstant ty <;> cases h2 : isShadowedProtectedConstant inst
      · exact ⟨rfl, rfl⟩
      · rw [h1, h2] at hok; simp at hok
      · rw [h1, h2] at hok; simp at hok
      · rw [h1, h2] at hok; simp at hok
  | oneApp ty inst ev =>
      unfold checkExprCanonical at hok
      unfold noShadowedConsts
      cases h1 : isShadowedProtectedConstant ty <;> cases h2 : isShadowedProtectedConstant inst
      · exact ⟨rfl, rfl⟩
      · rw [h1, h2] at hok; simp at hok
      · rw [h1, h2] at hok; simp at hok
      · rw [h1, h2] at hok; simp at hok

/-- Master structural soundness: `checkExprCanonical e = .cmpOk` guarantees EVERY `OfNat Nat`,
    `Zero Nat`, and `One Nat` subexpression evaluates faithfully to its canonical numeral. -/
theorem thm_checkExprCanonical_ok_all_nat_ofnat_faithful (e : CExpr)
    (hok : checkExprCanonical e = .cmpOk) :
    allNatOfNatFaithful e := by
  induction e with
  | bvar _ => trivial
  | sort _ => trivial
  | const _ _ => trivial
  | app f a ihf iha =>
      unfold checkExprCanonical at hok
      cases hf : checkExprCanonical f with
      | cmpOk => rw [hf] at hok; exact ⟨ihf hf, iha hok⟩
      | _ => rw [hf] at hok; cases hok
  | forallE _ d b ihd ihb =>
      unfold checkExprCanonical at hok
      cases hd : checkExprCanonical d with
      | cmpOk => rw [hd] at hok; exact ⟨ihd hd, ihb hok⟩
      | _ => rw [hd] at hok; cases hok
  | lam _ d b ihd ihb =>
      unfold checkExprCanonical at hok
      cases hd : checkExprCanonical d with
      | cmpOk => rw [hd] at hok; exact ⟨ihd hd, ihb hok⟩
      | _ => rw [hd] at hok; cases hok
  | natLit _ => trivial
  | ofNatApp ty num inst ev =>
      intro hty
      subst hty
      exact thm_checkExprCanonical_ofnat_nat_sound num inst ev hok
  | zeroApp ty inst ev =>
      intro hty
      subst hty
      unfold checkExprCanonical at hok
      by_cases hsh : isShadowedProtectedConstant "Nat" || isShadowedProtectedConstant inst
      · simp [hsh] at hok
      · simp [hsh] at hok
        by_cases hc : isCanonicalZeroInst "Nat" inst ev
        · unfold isCanonicalZeroInst at hc; simp at hc; exact hc.1
        · simp [hc] at hok
  | oneApp ty inst ev =>
      intro hty
      subst hty
      unfold checkExprCanonical at hok
      by_cases hsh : isShadowedProtectedConstant "Nat" || isShadowedProtectedConstant inst
      · simp [hsh] at hok
      · simp [hsh] at hok
        by_cases hc : isCanonicalOneInst "Nat" inst ev
        · unfold isCanonicalOneInst at hc; simp at hc; exact hc.1
        · simp [hc] at hok

-- =========================================================================
-- 3. Canonical Signature Normalization, Alpha-Equiv & Anti-Vacuous Binding
-- =========================================================================

/-- Erases cosmetic binder names and normalizes ONLY canonical `OfNat`/`Zero`/`One` numerals. -/
def normalizeCanonExpr : CExpr → CExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const nm us => .const nm us
  | .app f a => .app (normalizeCanonExpr f) (normalizeCanonExpr a)
  | .forallE _ d b => .forallE "_" (normalizeCanonExpr d) (normalizeCanonExpr b)
  | .lam _ d b => .lam "_" (normalizeCanonExpr d) (normalizeCanonExpr b)
  | .natLit n => .natLit n
  | .ofNatApp ty num inst ev =>
      if ty == "Nat" && isCanonicalOfNatInst ty num inst ev then
        .natLit num
      else
        .ofNatApp ty num inst ev
  | .zeroApp ty inst ev =>
      if ty == "Nat" && isCanonicalZeroInst ty inst ev then
        .natLit 0
      else
        .zeroApp ty inst ev
  | .oneApp ty inst ev =>
      if ty == "Nat" && isCanonicalOneInst ty inst ev then
        .natLit 1
      else
        .oneApp ty inst ev

/-- Canonical alpha + verified-numeral signature equality. -/
def canonSigEq (a b : CExpr) : Bool :=
  normalizeCanonExpr a == normalizeCanonExpr b

/-- Extracts the leading `forallE` binder domain telescope (already normalized). -/
def peelForallDomains : CExpr → List CExpr
  | .forallE _ d b => normalizeCanonExpr d :: peelForallDomains b
  | _ => []

/-- Detects logically vacuous premise domains (`False`, `¬True`, `True → False`, `a = b` for `a ≠ b`, `Empty`). -/
def isVacuousPremiseDomain (d : CExpr) : Bool :=
  match normalizeCanonExpr d with
  | .const "False" [] => true
  | .const "Empty" [] => true
  | .const "PEmpty" _ => true
  | .app (.const "Not" []) (.const "True" []) => true
  | .forallE _ (.const "True" []) (.const "False" []) => true
  | .app (.app (.app (.const "Eq" _) (.const "Nat" [])) (.natLit a)) (.natLit b) => a != b
  | _ => false

/-- Returns `true` iff any leading `forallE` premise domain is vacuous (NEVER flags codomain `P → False`). -/
def hasVacuousPremise : CExpr → Bool
  | .forallE _ d b => isVacuousPremiseDomain d || hasVacuousPremise b
  | _ => false

/-- Closed standard Lean 4 axiom set (`propext`, `Classical.choice`, `Quot.sound`). -/
def isStdAxiom (ax : String) : Bool :=
  ax == "propext" || ax == "Classical.choice" || ax == "Quot.sound"

/-- Axiom allowlist predicate (standard axioms + explicit caller allowlist). -/
def isAxiomAllowed (extraAllow : List String) (ax : String) : Bool :=
  isStdAxiom ax || extraAllow.contains ax

def axiomsAllowed (extraAllow axs : List String) : Bool :=
  axs.all (isAxiomAllowed extraAllow)

/-- Complete statement signature audited by `Comparator.verify_statement`. -/
structure StatementSig where
  name           : String
  levelParams    : List String
  ty             : CExpr
  axioms         : List String
  isUnsafe       : Bool
  hasImplBy      : Bool
  kernelVerified : Bool
  deriving DecidableEq, Repr

/-- Complete fail-closed statement comparator mirroring `lean_pkg/comparator.taut::Comparator.verify_statement`. -/
def compareStatement (extraAllow : List String) (spec proof : StatementSig) : ComparatorErrKind :=
  if proof.name != spec.name then
    .cmpMissingTarget
  else if !proof.kernelVerified then
    .cmpKernelRejected
  else if proof.isUnsafe || proof.hasImplBy then
    .cmpUnsafeOrTaint
  else if !axiomsAllowed extraAllow proof.axioms then
    .cmpAxiomViolation
  else
    match checkExprCanonical proof.ty with
    | .cmpOk =>
        if hasVacuousPremise proof.ty && !hasVacuousPremise spec.ty then
          .cmpVacuousPremise
        else if proof.levelParams.length != spec.levelParams.length then
          .cmpUniverseWeakening
        else if peelForallDomains proof.ty != peelForallDomains spec.ty then
          .cmpBinderWeakening
        else if !canonSigEq spec.ty proof.ty then
          .cmpSignatureMismatch
        else
          .cmpOk
    | err => err

theorem thm_normalizeCanonExpr_idempotent (e : CExpr) :
    normalizeCanonExpr (normalizeCanonExpr e) = normalizeCanonExpr e := by
  induction e with
  | bvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [normalizeCanonExpr, ihf, iha]
  | forallE _ d b ihd ihb => simp [normalizeCanonExpr, ihd, ihb]
  | lam _ d b ihd ihb => simp [normalizeCanonExpr, ihd, ihb]
  | natLit _ => rfl
  | ofNatApp ty num inst ev =>
      unfold normalizeCanonExpr
      by_cases hc : (ty == "Nat" && isCanonicalOfNatInst ty num inst ev) = true
      · simp [hc, normalizeCanonExpr]
      · simp [hc, normalizeCanonExpr]
  | zeroApp ty inst ev =>
      unfold normalizeCanonExpr
      by_cases hc : (ty == "Nat" && isCanonicalZeroInst ty inst ev) = true
      · simp [hc, normalizeCanonExpr]
      · simp [hc, normalizeCanonExpr]
  | oneApp ty inst ev =>
      unfold normalizeCanonExpr
      by_cases hc : (ty == "Nat" && isCanonicalOneInst ty inst ev) = true
      · simp [hc, normalizeCanonExpr]
      · simp [hc, normalizeCanonExpr]

theorem thm_canonSigEq_refl (e : CExpr) : canonSigEq e e = true := by
  unfold canonSigEq
  simp

theorem thm_canonSigEq_symm (a b : CExpr) (h : canonSigEq a b = true) :
    canonSigEq b a = true := by
  unfold canonSigEq at h ⊢
  simp only [beq_iff_eq] at h ⊢
  exact h.symm

theorem thm_canonSigEq_trans (a b c : CExpr)
    (h1 : canonSigEq a b = true) (h2 : canonSigEq b c = true) :
    canonSigEq a c = true := by
  unfold canonSigEq at h1 h2 ⊢
  simp only [beq_iff_eq] at h1 h2 ⊢
  exact h1.trans h2

theorem thm_alpha_rename_forall_equiv (x y : String) (d b : CExpr) :
    canonSigEq (.forallE x d b) (.forallE y d b) = true := by
  simp [canonSigEq, normalizeCanonExpr]

theorem thm_alpha_rename_lam_equiv (x y : String) (d b : CExpr) :
    canonSigEq (.lam x d b) (.lam y d b) = true := by
  simp [canonSigEq, normalizeCanonExpr]

theorem thm_canonical_ofnat_normalizes_to_natLit (k : Nat) :
    normalizeCanonExpr (.ofNatApp "Nat" k "instOfNatNat" (some k)) = .natLit k := by
  simp [normalizeCanonExpr, isCanonicalOfNatInst]

theorem thm_hijacked_ofnat_never_normalizes_to_lit :
    normalizeCanonExpr (.ofNatApp "Nat" 1 "localInstOfNatNat1" (some 0)) ≠ .natLit 0 ∧
    normalizeCanonExpr (.ofNatApp "Nat" 1 "localInstOfNatNat1" (some 0)) ≠ .natLit 1 := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 3a: Dropping/altering universe parameters rejected fail-closed! -/
theorem thm_red_counterexample_universe_weakening_rejected :
    let spec : StatementSig := {
      name := "Poly.id", levelParams := ["u", "v"], ty := .forallE "x" (.const "Nat" []) (.const "True" []),
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    let proof : StatementSig := {
      name := "Poly.id", levelParams := ["u"], ty := .forallE "x" (.const "Nat" []) (.const "True" []),
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    compareStatement [] spec proof = .cmpUniverseWeakening := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 3b: Weakening binder domain (`Nat` -> `Bool`) rejected fail-closed! -/
theorem thm_red_counterexample_binder_weakening_rejected :
    let spec : StatementSig := {
      name := "Arith.ok", levelParams := [], ty := .forallE "n" (.const "Nat" []) (.const "True" []),
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    let proof : StatementSig := {
      name := "Arith.ok", levelParams := [], ty := .forallE "n" (.const "Bool" []) (.const "True" []),
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    compareStatement [] spec proof = .cmpBinderWeakening := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 3c: Injecting vacuous premise `∀ p : Prop, False → p` rejected fail-closed! -/
theorem thm_red_counterexample_vacuous_false_premise_rejected :
    let spec : StatementSig := {
      name := "Target.claim", levelParams := [],
      ty := .forallE "p" (.sort 0) (.bvar 0),
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    let proof : StatementSig := {
      name := "Target.claim", levelParams := [],
      ty := .forallE "p" (.sort 0) (.forallE "h" (.const "False" []) (.bvar 1)),
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    compareStatement [] spec proof = .cmpVacuousPremise := by
  decide

theorem thm_red_counterexample_vacuous_not_true_premise_rejected :
    hasVacuousPremise (.forallE "h" (.app (.const "Not" []) (.const "True" [])) (.bvar 0)) = true := by
  decide

theorem thm_red_counterexample_vacuous_zero_eq_one_premise_rejected :
    hasVacuousPremise (.forallE "h" (mkEqNat (.natLit 0) (.natLit 1)) (.const "False" [])) = true := by
  decide

/-- ZERO-FALSE-POSITIVE THEOREM: Standard negation `∀ P : Prop, P → False` (`Not P`) has
    `False` in the codomain, NOT the premise domain, so `hasVacuousPremise = false`! -/
theorem thm_negation_p_implies_false_not_vacuous :
    hasVacuousPremise (.forallE "P" (.sort 0) (.forallE "h" (.bvar 0) (.const "False" []))) = false := by
  decide

theorem thm_compareStatement_refl_canonical (extra : List String) (s : StatementSig)
    (hkv : s.kernelVerified = true)
    (hsafe : s.isUnsafe = false)
    (himpl : s.hasImplBy = false)
    (hax : axiomsAllowed extra s.axioms = true)
    (hcan : checkExprCanonical s.ty = .cmpOk) :
    compareStatement extra s s = .cmpOk := by
  unfold compareStatement
  simp [hkv, hsafe, himpl, hax, hcan, canonSigEq]

theorem thm_compareStatement_symm_on_valid (extra : List String) (s p : StatementSig)
    (hsp : compareStatement extra s p = .cmpOk)
    (hkv : s.kernelVerified = true)
    (hsafe : s.isUnsafe = false)
    (himpl : s.hasImplBy = false)
    (hax : axiomsAllowed extra s.axioms = true)
    (hcan : checkExprCanonical s.ty = .cmpOk)
    (hvac : hasVacuousPremise s.ty = false) :
    compareStatement extra p s = .cmpOk := by
  unfold compareStatement at hsp ⊢
  split at hsp; · cases hsp
  split at hsp; · cases hsp
  split at hsp; · cases hsp
  split at hsp; · cases hsp
  cases hcp : checkExprCanonical p.ty with
  | cmpOk =>
      rw [hcp] at hsp
      simp only [] at hsp
      split at hsp; · cases hsp
      split at hsp; · cases hsp
      split at hsp; · cases hsp
      split at hsp; · cases hsp
      rename_i hnm _ _ _ _ hlp hdom hsig
      have hnm_eq : p.name = s.name := by simpa using hnm
      have hlp_eq : p.levelParams.length = s.levelParams.length := by simpa using hlp
      have hdom_eq : peelForallDomains p.ty = peelForallDomains s.ty := by simpa using hdom
      have hsig_eq : canonSigEq s.ty p.ty = true := by simpa using hsig
      have hsig_sym := thm_canonSigEq_symm s.ty p.ty hsig_eq
      simp [hnm_eq.symm, hkv, hsafe, himpl, hax, hcan, hvac, hlp_eq.symm, hdom_eq.symm, hsig_sym]
  | _ => rw [hcp] at hsp; cases hsp

theorem thm_compareStatement_trans_on_valid (extra : List String) (a b c : StatementSig)
    (hab : compareStatement extra a b = .cmpOk)
    (hbc : compareStatement extra b c = .cmpOk) :
    compareStatement extra a c = .cmpOk := by
  unfold compareStatement at hab hbc ⊢
  split at hab; · cases hab
  split at hab; · cases hab
  split at hab; · cases hab
  split at hab; · cases hab
  cases hcb : checkExprCanonical b.ty with
  | cmpOk =>
      rw [hcb] at hab
      simp only [] at hab
      split at hab; · cases hab
      split at hab; · cases hab
      split at hab; · cases hab
      split at hab; · cases hab
      split at hbc; · cases hbc
      split at hbc; · cases hbc
      split at hbc; · cases hbc
      split at hbc; · cases hbc
      cases hcc : checkExprCanonical c.ty with
      | cmpOk =>
          rw [hcc] at hbc
          simp only [] at hbc
          split at hbc; · cases hbc
          split at hbc; · cases hbc
          split at hbc; · cases hbc
          split at hbc; · cases hbc
          rename_i hnm1 _ _ _ hvac1 hlp1 hdom1 hsig1 hnm2 hkv2 hsafe2 hax2 hvac2 hlp2 hdom2 hsig2
          have hnm1' : b.name = a.name := by simpa using hnm1
          have hnm2' : c.name = b.name := by simpa using hnm2
          have hnm_ac : c.name = a.name := hnm2'.trans hnm1'
          have hlp1' : b.levelParams.length = a.levelParams.length := by simpa using hlp1
          have hlp2' : c.levelParams.length = b.levelParams.length := by simpa using hlp2
          have hlp_ac : c.levelParams.length = a.levelParams.length := hlp2'.trans hlp1'
          have hdom1' : peelForallDomains b.ty = peelForallDomains a.ty := by simpa using hdom1
          have hdom2' : peelForallDomains c.ty = peelForallDomains b.ty := by simpa using hdom2
          have hdom_ac : peelForallDomains c.ty = peelForallDomains a.ty := hdom2'.trans hdom1'
          have hsig1' : canonSigEq a.ty b.ty = true := by simpa using hsig1
          have hsig2' : canonSigEq b.ty c.ty = true := by simpa using hsig2
          have hsig_ac := thm_canonSigEq_trans a.ty b.ty c.ty hsig1' hsig2'
          have hkv_c : c.kernelVerified = true := by simpa using hkv2
          have hsafe_c : (c.isUnsafe || c.hasImplBy) = false := by simpa using hsafe2
          have hax_c : axiomsAllowed extra c.axioms = true := by simpa using hax2
          have hvac_ac : (hasVacuousPremise c.ty && !hasVacuousPremise a.ty) = false := by
            cases hva : hasVacuousPremise a.ty
            · have hvb : hasVacuousPremise b.ty = false := by
                cases hb : hasVacuousPremise b.ty
                · rfl
                · rw [hb, hva] at hvac1; simp at hvac1
              cases hc : hasVacuousPremise c.ty
              · rfl
              · rw [hc, hvb] at hvac2; simp at hvac2
            · simp
          simp [hnm_ac, hkv_c, hsafe_c, hax_c, hvac_ac, hlp_ac, hdom_ac, hsig_ac]
      | _ => rw [hcc] at hbc; cases hbc
  | _ => rw [hcb] at hab; cases hab

/-- Master `Comparator.verify_statement` soundness theorem: `.cmpOk` implies EVERY security
    invariant simultaneously! -/
theorem thm_compareStatement_ok_implies_all_invariants (extra : List String) (spec proof : StatementSig)
    (hok : compareStatement extra spec proof = .cmpOk) :
    proof.name = spec.name ∧
    proof.kernelVerified = true ∧
    proof.isUnsafe = false ∧
    proof.hasImplBy = false ∧
    axiomsAllowed extra proof.axioms = true ∧
    checkExprCanonical proof.ty = .cmpOk ∧
    proof.levelParams.length = spec.levelParams.length ∧
    peelForallDomains proof.ty = peelForallDomains spec.ty ∧
    canonSigEq spec.ty proof.ty = true ∧
    noShadowedConsts proof.ty ∧
    allNatOfNatFaithful proof.ty := by
  unfold compareStatement at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  cases hcp : checkExprCanonical proof.ty with
  | cmpOk =>
      rw [hcp] at hok
      simp only [] at hok
      split at hok; · cases hok
      split at hok; · cases hok
      split at hok; · cases hok
      split at hok; · cases hok
      rename_i hnm hkv hsafe hax _ hlp hdom hsig
      have hnm' : proof.name = spec.name := by simpa using hnm
      have hkv' : proof.kernelVerified = true := by simpa using hkv
      have hsafe' : proof.isUnsafe = false ∧ proof.hasImplBy = false := by
        simpa [Bool.or_eq_false_iff] using hsafe
      have hax' : axiomsAllowed extra proof.axioms = true := by simpa using hax
      have hlp' : proof.levelParams.length = spec.levelParams.length := by simpa using hlp
      have hdom' : peelForallDomains proof.ty = peelForallDomains spec.ty := by simpa using hdom
      have hsig' : canonSigEq spec.ty proof.ty = true := by simpa using hsig
      exact ⟨hnm', hkv', hsafe'.1, hsafe'.2, hax', rfl, hlp', hdom', hsig',
        thm_checkExprCanonical_ok_no_shadowed_consts proof.ty hcp,
        thm_checkExprCanonical_ok_all_nat_ofnat_faithful proof.ty hcp⟩
  | _ => rw [hcp] at hok; cases hok

-- =========================================================================
-- 4. Axiom Monotonicity, Standard-Axiom Closure & Receipt Tamper-Evidence
-- =========================================================================

theorem thm_std_axioms_closed (ax : String) :
    isStdAxiom ax = true ↔ (ax = "propext" ∨ ax = "Classical.choice" ∨ ax = "Quot.sound") := by
  unfold isStdAxiom
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h; rcases h with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h; rcases h with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

/-- RED-FORMAL COUNTEREXAMPLE 4a: `sorryAx` rejected fail-closed by `Comparator`! -/
theorem thm_red_counterexample_sorry_ax_rejected :
    let s : StatementSig := {
      name := "T.ok", levelParams := [], ty := .const "True" [],
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    let p : StatementSig := { s with axioms := ["sorryAx"] }
    compareStatement [] s p = .cmpAxiomViolation := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 4b: `Lean.ofReduceBool` and `Lean.trustCompiler` rejected! -/
theorem thm_red_counterexample_compiler_trust_axioms_rejected :
    let s : StatementSig := {
      name := "T.ok", levelParams := [], ty := .const "True" [],
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    compareStatement [] s { s with axioms := ["Lean.ofReduceBool"] } = .cmpAxiomViolation ∧
    compareStatement [] s { s with axioms := ["Lean.trustCompiler"] } = .cmpAxiomViolation ∧
    compareStatement [] s { s with axioms := ["Evil.customAxiom"] } = .cmpAxiomViolation := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 4c: `unsafe` and `@[implemented_by]` taint rejected! -/
theorem thm_red_counterexample_unsafe_and_impl_by_rejected :
    let s : StatementSig := {
      name := "T.ok", levelParams := [], ty := .const "True" [],
      axioms := [], isUnsafe := false, hasImplBy := false, kernelVerified := true
    }
    compareStatement [] s { s with isUnsafe := true } = .cmpUnsafeOrTaint ∧
    compareStatement [] s { s with hasImplBy := true } = .cmpUnsafeOrTaint := by
  decide

theorem thm_axioms_allowed_subset_monotone (extra A B : List String)
    (hsub : ∀ x ∈ A, x ∈ B) (hB : axiomsAllowed extra B = true) :
    axiomsAllowed extra A = true := by
  unfold axiomsAllowed at hB ⊢
  rw [List.all_eq_true] at hB ⊢
  intro x hx
  exact hB x (hsub x hx)

theorem thm_axioms_allowed_policy_monotone (e1 e2 A : List String)
    (hsub : ∀ x ∈ e1, x ∈ e2) (h1 : axiomsAllowed e1 A = true) :
    axiomsAllowed e2 A = true := by
  unfold axiomsAllowed at h1 ⊢
  rw [List.all_eq_true] at h1 ⊢
  intro x hx
  have hallow := h1 x hx
  unfold isAxiomAllowed at hallow ⊢
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hallow ⊢
  rcases hallow with hstd | hmem
  · exact Or.inl hstd
  · exact Or.inr (hsub x hmem)

theorem thm_axioms_allowed_append (extra a b : List String) :
    axiomsAllowed extra (a ++ b) = (axiomsAllowed extra a && axiomsAllowed extra b) := by
  unfold axiomsAllowed
  exact List.all_append

theorem thm_axioms_allowed_std_closure (axs : List String)
    (hstd : ∀ a ∈ axs, a = "propext" ∨ a = "Classical.choice" ∨ a = "Quot.sound") :
    axiomsAllowed [] axs = true := by
  unfold axiomsAllowed
  rw [List.all_eq_true]
  intro a ha
  unfold isAxiomAllowed
  rw [(thm_std_axioms_closed a).mpr (hstd a ha)]
  rfl

/-- Receipt status tag for Default-ON Comparator vs auditable `--no-comparator` opt-out. -/
def receiptStatusTag (comparatorEnabled : Bool) (err : ComparatorErrKind) : String :=
  if !comparatorEnabled then
    "BYPASSED_AUDITED"
  else
    match err with
    | .cmpOk => "VERIFIED"
    | _ => "REJECTED"

/-- Bundle digest verification mirroring `verify_bundle_sha256`. -/
def verifyArtifactDigest (expected actual : String) : ComparatorErrKind :=
  if expected.length == 64 && actual.length == 64 && expected == actual then
    .cmpOk
  else
    .cmpTamperedArtifact

/-- Canonical Comparator receipt structure. -/
structure ComparatorReceipt where
  comparatorEnabled : Bool
  statusTag         : String
  specSha256        : String
  proofSha256       : String
  theoremCount      : Nat
  deriving DecidableEq, Repr

/-- Length-framed token preventing delimiter collisions in receipt hashing. -/
abbrev FrameToken := Nat × String

def frameField (s : String) : FrameToken := (s.length, s)

def canonicalReceiptPayload (r : ComparatorReceipt) : List FrameToken :=
  [ frameField "tautlean-comparator-receipt-v1"
  , frameField (if r.comparatorEnabled then "comparator=ON" else "comparator=BYPASSED_AUDITED")
  , frameField r.statusTag
  , frameField r.specSha256
  , frameField r.proofSha256
  , frameField (toString r.theoremCount)
  ]

/-- RED-FORMAL COUNTEREXAMPLE 4d: Tampered bundle SHA-256 rejected fail-closed! -/
theorem thm_red_counterexample_tampered_bundle_sha_rejected :
    let good := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    let bad  := "baaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    verifyArtifactDigest good bad = .cmpTamperedArtifact := by
  decide

theorem thm_verifyArtifactDigest_ok_iff (expected actual : String) :
    verifyArtifactDigest expected actual = .cmpOk ↔
      expected.length = 64 ∧ actual.length = 64 ∧ expected = actual := by
  unfold verifyArtifactDigest
  by_cases h : (expected.length == 64 && actual.length == 64 && expected == actual) = true
  · simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun _ => ⟨h.1.1, h.1.2, h.2⟩, fun _ => trivial⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h
    constructor
    · intro hc; cases hc
    · intro ⟨h1, h2, h3⟩; exact False.elim (h ⟨h1, h2⟩ h3)

/-- Default-ON Auditability Theorem: `--no-comparator` opt-out ALWAYS emits `"BYPASSED_AUDITED"`
    and can NEVER produce `"VERIFIED"`! -/
theorem thm_opt_out_never_masquerades_as_verified (err : ComparatorErrKind) :
    receiptStatusTag false err = "BYPASSED_AUDITED" ∧
    receiptStatusTag false err ≠ "VERIFIED" := by
  simp [receiptStatusTag]

theorem thm_default_on_verified_iff_ok (err : ComparatorErrKind) :
    receiptStatusTag true err = "VERIFIED" ↔ err = .cmpOk := by
  cases err <;> simp [receiptStatusTag]

theorem thm_frameField_injective (s1 s2 : String) (h : frameField s1 = frameField s2) :
    s1 = s2 := by
  unfold frameField at h
  injection h

/-- Receipt payload injectivity across comparator toggle, status, spec digest, and proof digest. -/
theorem thm_receipt_payload_distinguishes_opt_out (r1 r2 : ComparatorReceipt)
    (h1 : r1.comparatorEnabled = true) (h2 : r2.comparatorEnabled = false) :
    canonicalReceiptPayload r1 ≠ canonicalReceiptPayload r2 := by
  intro heq
  unfold canonicalReceiptPayload at heq
  simp only [h1, h2, ↓reduceIte, List.cons.injEq] at heq
  have hstr := thm_frameField_injective _ _ heq.2.1
  exact absurd hstr (by decide)

theorem thm_receipt_payload_distinguishes_status (r1 r2 : ComparatorReceipt)
    (hneq : r1.statusTag ≠ r2.statusTag) :
    canonicalReceiptPayload r1 ≠ canonicalReceiptPayload r2 := by
  intro heq
  unfold canonicalReceiptPayload at heq
  simp only [List.cons.injEq] at heq
  exact hneq (thm_frameField_injective _ _ heq.2.2.1)

theorem thm_receipt_payload_distinguishes_spec_sha (r1 r2 : ComparatorReceipt)
    (hneq : r1.specSha256 ≠ r2.specSha256) :
    canonicalReceiptPayload r1 ≠ canonicalReceiptPayload r2 := by
  intro heq
  unfold canonicalReceiptPayload at heq
  simp only [List.cons.injEq] at heq
  exact hneq (thm_frameField_injective _ _ heq.2.2.2.1)

theorem thm_receipt_payload_distinguishes_proof_sha (r1 r2 : ComparatorReceipt)
    (hneq : r1.proofSha256 ≠ r2.proofSha256) :
    canonicalReceiptPayload r1 ≠ canonicalReceiptPayload r2 := by
  intro heq
  unfold canonicalReceiptPayload at heq
  simp only [List.cons.injEq] at heq
  exact hneq (thm_frameField_injective _ _ heq.2.2.2.2.1)

/-- Tamper-evidence under any collision-resistant hash: flipping `--no-comparator` OR tampering
    status/spec/proof digests ALWAYS alters the receipt digest! -/
theorem thm_receipt_tamper_detected_under_cr_hash
    (hashFn : List FrameToken → String)
    (hcr : ∀ a b, hashFn a = hashFn b → a = b)
    (r1 r2 : ComparatorReceipt)
    (hdiff : r1.comparatorEnabled ≠ r2.comparatorEnabled ∨
             r1.statusTag ≠ r2.statusTag ∨
             r1.specSha256 ≠ r2.specSha256 ∨
             r1.proofSha256 ≠ r2.proofSha256) :
    hashFn (canonicalReceiptPayload r1) ≠ hashFn (canonicalReceiptPayload r2) := by
  intro hEq
  have hp := hcr _ _ hEq
  rcases hdiff with hc | hs | hsp | hpr
  · cases hc1 : r1.comparatorEnabled <;> cases hc2 : r2.comparatorEnabled
    · exact hc (hc1.trans hc2.symm)
    · exact thm_receipt_payload_distinguishes_opt_out r2 r1 hc2 hc1 hp.symm
    · exact thm_receipt_payload_distinguishes_opt_out r1 r2 hc1 hc2 hp
    · exact hc (hc1.trans hc2.symm)
  · exact thm_receipt_payload_distinguishes_status r1 r2 hs hp
  · exact thm_receipt_payload_distinguishes_spec_sha r1 r2 hsp hp
  · exact thm_receipt_payload_distinguishes_proof_sha r1 r2 hpr hp

-- =========================================================================
-- 5. Drop-In `leanchecker` / `lake` CLI Compatibility Shim Soundness
-- =========================================================================

def MAX_MODULE_NAME_LEN : Nat := 256
def MAX_MODULE_SEGMENTS : Nat := 16
def MIN_OLEAN_BYTES : Nat := 40
def MAX_OLEAN_BYTES : Nat := 536870912 -- 512 MiB hard DoS bound

def isAsciiAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def isModSegStartChar (c : Char) : Bool :=
  isAsciiAlpha c || c == '_'

def isModSegChar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c || c == '_' || c == '\''

def isValidModSegChars : List Char → Bool
  | [] => false
  | c0 :: rest => isModSegStartChar c0 && rest.all isModSegChar

def isValidModSeg (seg : String) : Bool :=
  isValidModSegChars seg.toList

/-- Strict fail-closed Lean 4 module-name validator mirroring
    `cli/leanchecker_shim.taut::validate_leanchecker_module_name`. -/
def validateModuleName (m : String) : Bool :=
  let n := m.length
  if n == 0 || n > MAX_MODULE_NAME_LEN then
    false
  else
    let segs := splitDotSegs m
    segs.length > 0 && segs.length ≤ MAX_MODULE_SEGMENTS && segs.all isValidModSegChars

/-- Maps a validated dotted module name (`Init.Data.Nat`) to a relative path (`Init/Data/Nat`). -/
def moduleNameToRelPath (m : String) : String :=
  String.ofList (m.toList.map fun c => if c == '.' then '/' else c)

/-- `.olean` 5-byte magic prefix (`"olean"` = `[0x6f, 0x6c, 0x65, 0x61, 0x6e]`) + safe bounds. -/
def OLEAN_MAGIC_PREFIX : List UInt8 := [0x6f, 0x6c, 0x65, 0x61, 0x6e]

def validateOleanHeader (magic : List UInt8) (sizeBytes : Nat) : Bool :=
  magic.take 5 == OLEAN_MAGIC_PREFIX &&
  sizeBytes ≥ MIN_OLEAN_BYTES &&
  sizeBytes ≤ MAX_OLEAN_BYTES

/-- Shim invocation outcome & exit-code contract. -/
inductive ShimOutcome where
  | shimVerified
  | shimVerifyFailed
  | shimMissingModule
  | shimCorruptOlean
  | shimBadCliArg
  deriving DecidableEq, Repr

def shimExitCode : ShimOutcome → Nat
  | .shimVerified => 0
  | .shimVerifyFailed => 1
  | .shimMissingModule => 1
  | .shimCorruptOlean => 1
  | .shimBadCliArg => 2

/-- `--fresh` option wiring into elaborator/kernel cache policy. -/
structure ShimExecPolicy where
  fresh             : Bool
  useCache          : Bool
  comparatorEnabled : Bool
  deriving DecidableEq, Repr

def resolveShimPolicy (fresh noComparator : Bool) : ShimExecPolicy :=
  { fresh := fresh
  , useCache := !fresh
  , comparatorEnabled := !noComparator
  }

/-- Native CLI subcommands (proving zero interference from opt-in shim routing). -/
inductive CliRoute where
  | routeNative (subcmd : String)
  | routeShim
  | routeShimInfo
  | routeVersion
  | routeCompare
  | routeVerifyProofs
  | routeError
  deriving DecidableEq, Repr

def isExistingNativeSubcmd (s : String) : Bool :=
  s == "check" || s == "verify-file" || s == "pack-lib" || s == "verify-lib" ||
  s == "list-lib" || s == "export-theorems" || s == "verify-bundle" ||
  s == "emit-exec" || s == "verify-exec" || s == "compile-defs" ||
  s == "verify-exec-bundle" || s == "check-fragment" ||
  s == "emit-prelude-cache" || s == "solve-smt2" || s == "worker"

def dispatchCliFirstArg (arg0 : String) : CliRoute :=
  if arg0 == "--leanchecker-compat" || arg0 == "leanchecker" then
    .routeShim
  else if arg0 == "shim-info" then
    .routeShimInfo
  else if arg0 == "--version" || arg0 == "-V" then
    .routeVersion
  else if arg0 == "compare" then
    .routeCompare
  else if arg0 == "verify-proofs" then
    .routeVerifyProofs
  else if isExistingNativeSubcmd arg0 then
    .routeNative arg0
  else
    .routeError

/-- RED-FORMAL COUNTEREXAMPLE 5a: Path-traversal module name `../evil` rejected fail-closed! -/
theorem thm_red_counterexample_path_traversal_dotdot_rejected :
    validateModuleName "../evil" = false := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 5b: Absolute path `/etc/passwd` rejected fail-closed! -/
theorem thm_red_counterexample_abs_path_module_rejected :
    validateModuleName "/etc/passwd" = false := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 5c: Embedded traversal, backslash, colon, double-dot & empty rejected! -/
theorem thm_red_counterexample_malformed_module_names_rejected :
    validateModuleName "" = false ∧
    validateModuleName "Foo/../Bar" = false ∧
    validateModuleName "Foo\\Bar" = false ∧
    validateModuleName "C:Evil" = false ∧
    validateModuleName "Foo..Bar" = false ∧
    validateModuleName ".Foo" = false ∧
    validateModuleName "Foo." = false ∧
    validateModuleName "Foo\nBar" = false := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 5d: Corrupted `.olean` magic header rejected fail-closed! -/
theorem thm_red_counterexample_bad_olean_magic_rejected :
    validateOleanHeader [0x7f, 0x45, 0x4c, 0x46, 0x02] 1024 = false := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 5e: Truncated (`< 40B`) and oversized (`> 512 MiB`) `.olean` rejected! -/
theorem thm_red_counterexample_olean_bounds_enforced :
    validateOleanHeader OLEAN_MAGIC_PREFIX 0 = false ∧
    validateOleanHeader OLEAN_MAGIC_PREFIX 39 = false ∧
    validateOleanHeader OLEAN_MAGIC_PREFIX (MAX_OLEAN_BYTES + 1) = false := by
  decide

theorem thm_valid_olean_header_accepted :
    validateOleanHeader OLEAN_MAGIC_PREFIX 40 = true ∧
    validateOleanHeader OLEAN_MAGIC_PREFIX 65536 = true ∧
    validateOleanHeader OLEAN_MAGIC_PREFIX MAX_OLEAN_BYTES = true := by
  decide

theorem thm_valid_module_names_accepted :
    validateModuleName "Main" = true ∧
    validateModuleName "Init.Data.Nat.Basic" = true ∧
    validateModuleName "Mathlib.Algebra.Ring_1" = true ∧
    validateModuleName "Lean.Elab.Tactic'" = true := by
  decide

theorem thm_validateModuleName_bounds_and_nonempty (m : String)
    (hok : validateModuleName m = true) :
    1 ≤ m.length ∧ m.length ≤ MAX_MODULE_NAME_LEN := by
  unfold validateModuleName at hok
  by_cases hbad : m.length == 0 || m.length > MAX_MODULE_NAME_LEN
  · simp [hbad] at hok
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
    omega

theorem thm_isModSegChar_forbids_dangerous_chars (c : Char)
    (hc : isModSegChar c = true) :
    c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ ':' ∧ c ≠ '.' ∧ c ≠ '\x00' ∧ c ≠ '\n' := by
  unfold isModSegChar isAsciiAlpha isAsciiDigit at hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; subst heq; revert hc; decide)

theorem thm_isValidModSeg_nonempty_and_no_slash (seg : String)
    (hseg : isValidModSeg seg = true) :
    seg.toList ≠ [] ∧ '/' ∉ seg.toList ∧ '\\' ∉ seg.toList ∧ ':' ∉ seg.toList ∧ '.' ∉ seg.toList := by
  unfold isValidModSeg isValidModSegChars at hseg
  cases hl : seg.toList with
  | nil => rw [hl] at hseg; cases hseg
  | cons c0 rest =>
      rw [hl] at hseg
      simp only [Bool.and_eq_true, List.all_eq_true] at hseg
      have h0 : isModSegChar c0 = true := by
        unfold isModSegStartChar at hseg
        unfold isModSegChar
        rcases Bool.or_eq_true _ _ |>.mp hseg.1 with ha | hu
        · simp [ha]
        · simp [hu]
      have h0_safe := thm_isModSegChar_forbids_dangerous_chars c0 h0
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact h0_safe.1 rfl
        · exact (thm_isModSegChar_forbids_dangerous_chars '/' (hseg.2 '/' hrest)).1 rfl
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact h0_safe.2.1 rfl
        · exact (thm_isModSegChar_forbids_dangerous_chars '\\' (hseg.2 '\\' hrest)).2.1 rfl
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact h0_safe.2.2.1 rfl
        · exact (thm_isModSegChar_forbids_dangerous_chars ':' (hseg.2 ':' hrest)).2.2.1 rfl
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact h0_safe.2.2.2.1 rfl
        · exact (thm_isModSegChar_forbids_dangerous_chars '.' (hseg.2 '.' hrest)).2.2.2.1 rfl

theorem thm_moduleNameToRelPath_concrete_examples :
    moduleNameToRelPath "Init.Data.Nat" = "Init/Data/Nat" ∧
    moduleNameToRelPath "Main" = "Main" := by
  decide

theorem thm_fresh_mode_disables_cache (noComparator : Bool) :
    (resolveShimPolicy true noComparator).fresh = true ∧
    (resolveShimPolicy true noComparator).useCache = false := by
  simp [resolveShimPolicy]

theorem thm_shim_default_enables_comparator (fresh : Bool) :
    (resolveShimPolicy fresh false).comparatorEnabled = true := by
  simp [resolveShimPolicy]

theorem thm_shim_exit_code_iff_zero (out : ShimOutcome) :
    shimExitCode out = 0 ↔ out = .shimVerified := by
  cases out <;> simp [shimExitCode]

theorem thm_shim_exit_code_bounded (out : ShimOutcome) :
    shimExitCode out ≤ 2 := by
  cases out <;> decide

theorem thm_shim_errors_nonzero (out : ShimOutcome) (hne : out ≠ .shimVerified) :
    shimExitCode out ≠ 0 := by
  cases out
  · exact False.elim (hne rfl)
  · decide
  · decide
  · decide
  · decide

theorem thm_native_cli_dispatch_zero_interference (sub : String)
    (hnat : isExistingNativeSubcmd sub = true) :
    dispatchCliFirstArg sub = .routeNative sub := by
  unfold isExistingNativeSubcmd at hnat
  simp only [Bool.or_eq_true, beq_iff_eq] at hnat
  rcases hnat with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    (subst h; decide)

end TautLeanComparatorShimSoundness

-- =========================================================================
-- Strict Axiom Audit (MUST be empty or subset of [propext, Classical.choice, Quot.sound])
-- =========================================================================
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_local_ofnat_0_eq_1_passes_naive_kernel
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_local_ofnat_0_eq_1_rejected_by_comparator
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_redefined_instOfNatNat_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_hijacked_zero_instance_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_hijacked_one_instance_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_hijacked_ofnat_int_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_shadowed_eq_passes_naive_leaf_check
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_shadowed_eq_rejected_by_comparator
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_shadowed_nat_rejected_by_comparator
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_shadowed_ofnat_rejected_by_comparator
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_shadowed_core_types_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_forged_eq_inductive_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_forged_inhabited_false_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_forged_single_ctor_nat_rejected
#print axioms TautLeanComparatorShimSoundness.thm_canonical_numeral_zero_ne_one
#print axioms TautLeanComparatorShimSoundness.thm_canonical_numeral_injective
#print axioms TautLeanComparatorShimSoundness.thm_canonical_core_names_not_shadowed
#print axioms TautLeanComparatorShimSoundness.thm_canonical_decl_origins_accepted
#print axioms TautLeanComparatorShimSoundness.thm_canonical_ofnat_nat_accepted
#print axioms TautLeanComparatorShimSoundness.thm_checkExprCanonical_ofnat_nat_sound
#print axioms TautLeanComparatorShimSoundness.thm_checkExprCanonical_app_subexpr_monotonic
#print axioms TautLeanComparatorShimSoundness.thm_checkExprCanonical_forall_subexpr_monotonic
#print axioms TautLeanComparatorShimSoundness.thm_checkExprCanonical_lam_subexpr_monotonic
#print axioms TautLeanComparatorShimSoundness.thm_checkExprCanonical_ok_no_shadowed_consts
#print axioms TautLeanComparatorShimSoundness.thm_checkExprCanonical_ok_all_nat_ofnat_faithful
#print axioms TautLeanComparatorShimSoundness.thm_normalizeCanonExpr_idempotent
#print axioms TautLeanComparatorShimSoundness.thm_canonSigEq_refl
#print axioms TautLeanComparatorShimSoundness.thm_canonSigEq_symm
#print axioms TautLeanComparatorShimSoundness.thm_canonSigEq_trans
#print axioms TautLeanComparatorShimSoundness.thm_alpha_rename_forall_equiv
#print axioms TautLeanComparatorShimSoundness.thm_alpha_rename_lam_equiv
#print axioms TautLeanComparatorShimSoundness.thm_canonical_ofnat_normalizes_to_natLit
#print axioms TautLeanComparatorShimSoundness.thm_hijacked_ofnat_never_normalizes_to_lit
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_universe_weakening_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_binder_weakening_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_vacuous_false_premise_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_vacuous_not_true_premise_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_vacuous_zero_eq_one_premise_rejected
#print axioms TautLeanComparatorShimSoundness.thm_negation_p_implies_false_not_vacuous
#print axioms TautLeanComparatorShimSoundness.thm_compareStatement_refl_canonical
#print axioms TautLeanComparatorShimSoundness.thm_compareStatement_symm_on_valid
#print axioms TautLeanComparatorShimSoundness.thm_compareStatement_trans_on_valid
#print axioms TautLeanComparatorShimSoundness.thm_compareStatement_ok_implies_all_invariants
#print axioms TautLeanComparatorShimSoundness.thm_std_axioms_closed
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_sorry_ax_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_compiler_trust_axioms_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_unsafe_and_impl_by_rejected
#print axioms TautLeanComparatorShimSoundness.thm_axioms_allowed_subset_monotone
#print axioms TautLeanComparatorShimSoundness.thm_axioms_allowed_policy_monotone
#print axioms TautLeanComparatorShimSoundness.thm_axioms_allowed_append
#print axioms TautLeanComparatorShimSoundness.thm_axioms_allowed_std_closure
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_tampered_bundle_sha_rejected
#print axioms TautLeanComparatorShimSoundness.thm_verifyArtifactDigest_ok_iff
#print axioms TautLeanComparatorShimSoundness.thm_opt_out_never_masquerades_as_verified
#print axioms TautLeanComparatorShimSoundness.thm_default_on_verified_iff_ok
#print axioms TautLeanComparatorShimSoundness.thm_frameField_injective
#print axioms TautLeanComparatorShimSoundness.thm_receipt_payload_distinguishes_opt_out
#print axioms TautLeanComparatorShimSoundness.thm_receipt_payload_distinguishes_status
#print axioms TautLeanComparatorShimSoundness.thm_receipt_payload_distinguishes_spec_sha
#print axioms TautLeanComparatorShimSoundness.thm_receipt_payload_distinguishes_proof_sha
#print axioms TautLeanComparatorShimSoundness.thm_receipt_tamper_detected_under_cr_hash
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_path_traversal_dotdot_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_abs_path_module_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_malformed_module_names_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_bad_olean_magic_rejected
#print axioms TautLeanComparatorShimSoundness.thm_red_counterexample_olean_bounds_enforced
#print axioms TautLeanComparatorShimSoundness.thm_valid_olean_header_accepted
#print axioms TautLeanComparatorShimSoundness.thm_valid_module_names_accepted
#print axioms TautLeanComparatorShimSoundness.thm_validateModuleName_bounds_and_nonempty
#print axioms TautLeanComparatorShimSoundness.thm_isModSegChar_forbids_dangerous_chars
#print axioms TautLeanComparatorShimSoundness.thm_isValidModSeg_nonempty_and_no_slash
#print axioms TautLeanComparatorShimSoundness.thm_moduleNameToRelPath_concrete_examples
#print axioms TautLeanComparatorShimSoundness.thm_fresh_mode_disables_cache
#print axioms TautLeanComparatorShimSoundness.thm_shim_default_enables_comparator
#print axioms TautLeanComparatorShimSoundness.thm_shim_exit_code_iff_zero
#print axioms TautLeanComparatorShimSoundness.thm_shim_exit_code_bounded
#print axioms TautLeanComparatorShimSoundness.thm_shim_errors_nonzero
#print axioms TautLeanComparatorShimSoundness.thm_native_cli_dispatch_zero_interference

