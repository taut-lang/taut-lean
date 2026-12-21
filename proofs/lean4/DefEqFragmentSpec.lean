/-!
# Declarative Specification & Cache-Aware Soundness for a Fixed `def_eq` Fragment
(`proofs/lean4/DefEqFragmentSpec.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, standard axioms only)
declarative specification and cache-aware soundness proof for the fixed structural +
symmetric/transitive + delta/beta-head fragment of `lean_kernel/def_eq.taut`:

1. **Declarative relation `DefEqSpec Γ a b`** (auditable 8-rule specification).
2. **Explicit four-outcome checker result** (`eqTrue | eqFalse | fuelExhausted | unsupported`)
   mapping to `lean_kernel/def_eq.taut` raw status codes (`1`, `0`, `-1`, `-2`).
3. **Cache-aware soundness (`thm_cached_def_eq_sound`)**:
   - Assuming every cached `eqTrue` entry satisfies `DefEqSpec`, `isDefEqRaw` returning
     `eqTrue` (`1`) implies `DefEqSpec Γ (arena a) (arena b)` AND preserves the cache
     invariant after canonical symmetric insertion `(min(a, b), max(a, b)) ↦ eqTrue`.
4. **Recursion depth guard (`thm_rec_depth_exceeded_fuel_exhausted`)**:
   - On `recDepth > 4096`, `isDefEqRaw` returns `fuelExhausted` (`-1`), NEVER `eqFalse` (`0`)
     or `eqTrue` (`1`), and leaves the cache untouched.
5. **Out-of-fragment isolation (`thm_unsupported_outcome`)**:
   - Distinct out-of-fragment constructs return `unsupported`, NEVER `eqTrue` or `eqFalse`,
     and are never cached as `eqTrue`.
-/

namespace DefEqFragmentSpec

/-- Fixed fragment AST mirroring `lean_kernel/expr.taut` tags (`Sort`, `BVar`, `FVar`,
    `Const`, `App`, `Lam`, `ForallE`) plus an explicit `other` tag for constructs outside
    this fragment (projections, recursors, literals, quotient rules, eta). -/
inductive FExpr where
  | sort (u : Nat)
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | const (name : String)
  | app (f a : FExpr)
  | lam (ty body : FExpr)
  | forallE (ty body : FExpr)
  | other (tag : Nat)
  deriving DecidableEq

/-- Capture-avoiding De Bruijn shift on `FExpr`. -/
def FExpr.shift (t : FExpr) (cutoff delta : Nat) : FExpr :=
  match t with
  | .sort u => .sort u
  | .bvar i => .bvar (if i ≥ cutoff then i + delta else i)
  | .fvar id => .fvar id
  | .const n => .const n
  | .app f a => .app (f.shift cutoff delta) (a.shift cutoff delta)
  | .lam ty bd => .lam (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .forallE ty bd => .forallE (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .other tag => .other tag

/-- Capture-avoiding De Bruijn substitution on `FExpr`. -/
def FExpr.subst (t : FExpr) (target : Nat) (repl : FExpr) : FExpr :=
  match t with
  | .sort u => .sort u
  | .bvar i =>
    if i = target then repl.shift 0 target
    else if i > target then .bvar (i - 1)
    else .bvar i
  | .fvar id => .fvar id
  | .const n => .const n
  | .app f a => .app (f.subst target repl) (a.subst target repl)
  | .lam ty bd => .lam (ty.subst target repl) (bd.subst (target + 1) repl)
  | .forallE ty bd => .forallE (ty.subst target repl) (bd.subst (target + 1) repl)
  | .other tag => .other tag

/-- Instantiate bound variable `#0` with `arg` (beta-contraction body). -/
def FExpr.inst0 (body arg : FExpr) : FExpr :=
  body.subst 0 arg

/-- Global definition environment mapping defined constant names (`DK_DEF`) to their bodies. -/
abbrev FEnv := String → Option FExpr

/-- Declarative definitional equality specification for the fixed structural +
    symmetric/transitive + delta/beta-head fragment. -/
inductive DefEqSpec (Γ : FEnv) : FExpr → FExpr → Prop where
  | refl (a : FExpr) : DefEqSpec Γ a a
  | symm {a b : FExpr} : DefEqSpec Γ a b → DefEqSpec Γ b a
  | trans {a b c : FExpr} : DefEqSpec Γ a b → DefEqSpec Γ b c → DefEqSpec Γ a c
  | delta {c : String} {body : FExpr} : Γ c = some body → DefEqSpec Γ (.const c) body
  | beta (ty body arg : FExpr) : DefEqSpec Γ (.app (.lam ty body) arg) (body.inst0 arg)
  | app {f1 f2 a1 a2 : FExpr} :
      DefEqSpec Γ f1 f2 → DefEqSpec Γ a1 a2 → DefEqSpec Γ (.app f1 a1) (.app f2 a2)
  | lam {t1 t2 b1 b2 : FExpr} :
      DefEqSpec Γ t1 t2 → DefEqSpec Γ b1 b2 → DefEqSpec Γ (.lam t1 b1) (.lam t2 b2)
  | forallE {t1 t2 b1 b2 : FExpr} :
      DefEqSpec Γ t1 t2 → DefEqSpec Γ b1 b2 → DefEqSpec Γ (.forallE t1 b1) (.forallE t2 b2)

/-- Explicit checker outcome separating positive proof, negative answer, fuel/depth
    exhaustion (`FuelExhausted`), and out-of-fragment terms (`Unsupported`). -/
inductive DefEqOutcome where
  | eqTrue
  | eqFalse
  | fuelExhausted
  | unsupported
  deriving DecidableEq

/-- Maps `DefEqOutcome` to `lean_kernel/def_eq.taut` unboxed raw return codes. -/
def DefEqOutcome.toRawCode : DefEqOutcome → Int
  | .eqTrue        => 1
  | .eqFalse       => 0
  | .fuelExhausted => -1
  | .unsupported   => -2

/-- Recursion depth budget matching `if self.rec_depth > 4096` in `lean_kernel/def_eq.taut`. -/
def MAX_REC_DEPTH : Nat := 4096

/-- Predicate identifying terms outside the modeled fragment. -/
def isUnsupported : FExpr → Bool
  | .other _ => true
  | _        => false

/-- Single-step weak-head delta/beta reduction. -/
def whnfStep (Γ : FEnv) : FExpr → Option FExpr
  | .const c => Γ c
  | .app (.lam _ body) arg => some (body.inst0 arg)
  | .app f a =>
    match whnfStep Γ f with
    | some f' => some (.app f' a)
    | none    => none
  | _ => none

theorem thm_whnfStep_sound (Γ : FEnv) (e e' : FExpr)
    (h : whnfStep Γ e = some e') :
    DefEqSpec Γ e e' := by
  induction e generalizing e' with
  | const c =>
    unfold whnfStep at h
    exact DefEqSpec.delta h
  | app f a ihf _ =>
    cases f with
    | lam ty body =>
      unfold whnfStep at h
      injection h with heq
      subst heq
      exact DefEqSpec.beta ty body a
    | sort u =>
      unfold whnfStep at h
      cases h
    | bvar i =>
      unfold whnfStep at h
      cases h
    | fvar id =>
      unfold whnfStep at h
      cases h
    | const c =>
      unfold whnfStep at h
      cases hstep : Γ c with
      | none => simp [whnfStep, hstep] at h
      | some body =>
        simp [whnfStep, hstep] at h
        subst h
        exact DefEqSpec.app (DefEqSpec.delta hstep) (DefEqSpec.refl a)
    | app f1 a1 =>
      unfold whnfStep at h
      cases hstep : whnfStep Γ (.app f1 a1) with
      | none => simp [hstep] at h
      | some f' =>
        simp [hstep] at h
        subst h
        exact DefEqSpec.app (ihf f' hstep) (DefEqSpec.refl a)
    | forallE t b =>
      unfold whnfStep at h
      cases h
    | other tag =>
      unfold whnfStep at h
      cases h
  | sort _ => unfold whnfStep at h; cases h
  | bvar _ => unfold whnfStep at h; cases h
  | fvar _ => unfold whnfStep at h; cases h
  | lam _ _ => unfold whnfStep at h; cases h
  | forallE _ _ => unfold whnfStep at h; cases h
  | other _ => unfold whnfStep at h; cases h

/-- Bounded structural equality mirroring `is_struct_eq_rec` (`depth <= 256`). -/
def structEqBounded : Nat → FExpr → FExpr → Bool
  | 0, _, _ => false
  | _ + 1, .sort u1, .sort u2 => decide (u1 = u2)
  | _ + 1, .bvar i1, .bvar i2 => decide (i1 = i2)
  | _ + 1, .fvar x1, .fvar x2 => decide (x1 = x2)
  | _ + 1, .const c1, .const c2 => decide (c1 = c2)
  | d + 1, .app f1 a1, .app f2 a2 =>
    structEqBounded d f1 f2 && structEqBounded d a1 a2
  | d + 1, .lam t1 b1, .lam t2 b2 =>
    structEqBounded d t1 t2 && structEqBounded d b1 b2
  | d + 1, .forallE t1 b1, .forallE t2 b2 =>
    structEqBounded d t1 t2 && structEqBounded d b1 b2
  | _, _, _ => false

theorem thm_structEqBounded_sound (depth : Nat) (a b : FExpr)
    (h : structEqBounded depth a b = true) :
    a = b := by
  induction depth generalizing a b with
  | zero => cases h
  | succ d ih =>
    cases a <;> cases b <;> unfold structEqBounded at h
    all_goals first
      | cases h
      | (have heq := of_decide_eq_true h; subst heq; rfl)
      | (simp only [Bool.and_eq_true] at h
         have h1 := ih _ _ h.1
         have h2 := ih _ _ h.2
         subst h1; subst h2; rfl)

/-- Fuel-bounded core definitional equality checker for the fixed fragment
    (structural + symmetric/transitive + delta/beta-head). -/
def isDefEqCore (Γ : FEnv) : Nat → FExpr → FExpr → DefEqOutcome
  | 0, _, _ => .fuelExhausted
  | fuel + 1, a, b =>
    if a == b then
      .eqTrue
    else if isUnsupported a || isUnsupported b then
      .unsupported
    else
      match whnfStep Γ a with
      | some a' => isDefEqCore Γ fuel a' b
      | none =>
        match whnfStep Γ b with
        | some b' => isDefEqCore Γ fuel a b'
        | none =>
          match a, b with
          | .app f1 a1, .app f2 a2 =>
            match isDefEqCore Γ fuel f1 f2 with
            | .eqTrue => isDefEqCore Γ fuel a1 a2
            | other   => other
          | .lam t1 b1, .lam t2 b2 =>
            match isDefEqCore Γ fuel t1 t2 with
            | .eqTrue => isDefEqCore Γ fuel b1 b2
            | other   => other
          | .forallE t1 b1, .forallE t2 b2 =>
            match isDefEqCore Γ fuel t1 t2 with
            | .eqTrue => isDefEqCore Γ fuel b1 b2
            | other   => other
          | _, _ => .eqFalse

/-- Soundness of the uncached fragment core checker: every `.eqTrue` result witnesses
    a derivation in `DefEqSpec Γ a b`. -/
theorem thm_isDefEqCore_sound (Γ : FEnv) (fuel : Nat) (a b : FExpr)
    (h : isDefEqCore Γ fuel a b = .eqTrue) :
    DefEqSpec Γ a b := by
  induction fuel generalizing a b with
  | zero =>
    unfold isDefEqCore at h
    cases h
  | succ f ih =>
    unfold isDefEqCore at h
    split at h
    · rename_i heq
      have hab : a = b := beq_iff_eq.mp heq
      subst hab
      exact DefEqSpec.refl a
    · split at h
      · cases h
      · cases ha : whnfStep Γ a with
        | some a' =>
          simp only [ha] at h
          exact DefEqSpec.trans (thm_whnfStep_sound Γ a a' ha) (ih a' b h)
        | none =>
          simp only [ha] at h
          cases hb : whnfStep Γ b with
          | some b' =>
            simp only [hb] at h
            exact DefEqSpec.trans (ih a b' h) (DefEqSpec.symm (thm_whnfStep_sound Γ b b' hb))
          | none =>
            simp only [hb] at h
            cases a with
            | app f1 a1 =>
              cases b with
              | app f2 a2 =>
                simp only at h
                cases h1 : isDefEqCore Γ f f1 f2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.app (ih f1 f2 h1) (ih a1 a2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | lam t1 b1 =>
              cases b with
              | lam t2 b2 =>
                simp only at h
                cases h1 : isDefEqCore Γ f t1 t2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.lam (ih t1 t2 h1) (ih b1 b2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | forallE t1 b1 =>
              cases b with
              | forallE t2 b2 =>
                simp only at h
                cases h1 : isDefEqCore Γ f t1 t2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.forallE (ih t1 t2 h1) (ih b1 b2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | _ => cases h

/-- Canonical symmetric cache key `(min(a, b), max(a, b))` matching
    `lean_kernel/def_eq.taut:156-157`. -/
def canonKey (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

/-- Associative pair cache mirroring `IntPairCache` (`def_eq_cache`). -/
abbrev DefEqCache := List ((Nat × Nat) × DefEqOutcome)

def cacheGet (cache : DefEqCache) (k : Nat × Nat) : Option DefEqOutcome :=
  match cache with
  | [] => none
  | (k0, v) :: rest => if k0 == k then some v else cacheGet rest k

def cacheSet (cache : DefEqCache) (k : Nat × Nat) (v : DefEqOutcome) : DefEqCache :=
  (k, v) :: cache

/-- Cache Soundness Invariant: every `eqTrue` (`1`) entry in `cache` corresponds to a
    valid `DefEqSpec` derivation between `arena k1` and `arena k2`. -/
def CacheSound (Γ : FEnv) (arena : Nat → FExpr) (cache : DefEqCache) : Prop :=
  ∀ k1 k2, cacheGet cache (k1, k2) = some .eqTrue →
    DefEqSpec Γ (arena k1) (arena k2)

theorem thm_cacheGet_canonKey_sound (Γ : FEnv) (arena : Nat → FExpr)
    (cache : DefEqCache) (a b : Nat)
    (hinv : CacheSound Γ arena cache)
    (hhit : cacheGet cache (canonKey a b) = some .eqTrue) :
    DefEqSpec Γ (arena a) (arena b) := by
  unfold canonKey at hhit
  split at hhit
  · exact hinv a b hhit
  · exact DefEqSpec.symm (hinv b a hhit)

theorem thm_cacheSet_preserves_sound (Γ : FEnv) (arena : Nat → FExpr)
    (cache : DefEqCache) (a b : Nat) (out : DefEqOutcome)
    (hinv : CacheSound Γ arena cache)
    (hval : out = .eqTrue → DefEqSpec Γ (arena a) (arena b)) :
    CacheSound Γ arena (cacheSet cache (canonKey a b) out) := by
  intro k1 k2 hget
  unfold cacheSet cacheGet at hget
  split at hget
  · rename_i hkeq
    injection hget with hout
    have hspec : DefEqSpec Γ (arena a) (arena b) := hval hout
    have hpair : canonKey a b = (k1, k2) := beq_iff_eq.mp hkeq
    unfold canonKey at hpair
    split at hpair
    · injection hpair with h1 h2
      subst h1; subst h2
      exact hspec
    · injection hpair with h1 h2
      subst h1; subst h2
      exact DefEqSpec.symm hspec
  · exact hinv k1 k2 hget

/-- Cached definitional equality checker directly mirroring `lean_kernel/def_eq.taut:152-184`:
    1. `a == b` fast-path -> `eqTrue` (`1`);
    2. Symmetric cache lookup `(min(a,b), max(a,b))` -> cached outcome;
    3. Bounded structural equality (`depth <= 256`) -> cache `eqTrue` and return `eqTrue`;
    4. Depth guard `recDepth > 4096` -> return `fuelExhausted` (`-1`), never caching;
    5. Core fragment check -> cache ONLY definitive outcomes (`eqTrue`/`eqFalse`), never
       caching `fuelExhausted` or `unsupported`. -/
def isDefEqRaw (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b : Nat) : DefEqOutcome × DefEqCache :=
  if a == b then
    (.eqTrue, cache)
  else
    let k := canonKey a b
    match cacheGet cache k with
    | some out => (out, cache)
    | none =>
      if structEqBounded 256 (arena a) (arena b) then
        (.eqTrue, cacheSet cache k .eqTrue)
      else if recDepth > MAX_REC_DEPTH then
        (.fuelExhausted, cache)
      else
        let res := isDefEqCore Γ fuel (arena a) (arena b)
        match res with
        | .eqTrue => (.eqTrue, cacheSet cache k .eqTrue)
        | .eqFalse => (.eqFalse, cacheSet cache k .eqFalse)
        | .fuelExhausted => (.fuelExhausted, cache)
        | .unsupported => (.unsupported, cache)

/-- Main Cache-Aware Soundness Theorem (`thm_cached_def_eq_sound`):
    starting from any sound cache (`CacheSound`), `isDefEqRaw`:
    1. ALWAYS preserves `CacheSound` on the updated cache, AND
    2. whenever it returns `.eqTrue` (`1`), `DefEqSpec Γ (arena a) (arena b)` holds! -/
theorem thm_cached_def_eq_sound
    (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b : Nat)
    (hinv : CacheSound Γ arena cache) :
    let res := isDefEqRaw Γ arena fuel recDepth cache a b
    CacheSound Γ arena res.2 ∧
    (res.1 = .eqTrue → DefEqSpec Γ (arena a) (arena b)) := by
  dsimp only
  unfold isDefEqRaw
  by_cases hab : (a == b) = true
  · simp only [hab, ↓reduceIte]
    have heq : a = b := beq_iff_eq.mp hab
    subst heq
    exact ⟨hinv, fun _ => DefEqSpec.refl (arena a)⟩
  · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
    simp only [habf, Bool.false_eq_true, ↓reduceIte]
    cases hget : cacheGet cache (canonKey a b) with
    | some out =>
      simp only
      refine ⟨hinv, ?_⟩
      intro hout
      subst hout
      exact thm_cacheGet_canonKey_sound Γ arena cache a b hinv hget
    | none =>
      simp only
      by_cases hstruct : structEqBounded 256 (arena a) (arena b) = true
      · simp only [hstruct, ↓reduceIte]
        have hspec : DefEqSpec Γ (arena a) (arena b) := by
          rw [thm_structEqBounded_sound 256 (arena a) (arena b) hstruct]
          exact DefEqSpec.refl (arena b)
        exact ⟨thm_cacheSet_preserves_sound Γ arena cache a b .eqTrue hinv (fun _ => hspec),
               fun _ => hspec⟩
      · have hstructf : structEqBounded 256 (arena a) (arena b) = false := Bool.eq_false_iff.mpr hstruct
        simp only [hstructf, Bool.false_eq_true, ↓reduceIte]
        by_cases hdepth : recDepth > MAX_REC_DEPTH
        · simp only [hdepth, ↓reduceIte]
          exact ⟨hinv, fun h => by cases h⟩
        · simp only [hdepth, ↓reduceIte]
          cases hcore : isDefEqCore Γ fuel (arena a) (arena b) with
          | eqTrue =>
            have hspec : DefEqSpec Γ (arena a) (arena b) :=
              thm_isDefEqCore_sound Γ fuel (arena a) (arena b) hcore
            exact ⟨thm_cacheSet_preserves_sound Γ arena cache a b .eqTrue hinv (fun _ => hspec),
                   fun _ => hspec⟩
          | eqFalse =>
            exact ⟨thm_cacheSet_preserves_sound Γ arena cache a b .eqFalse hinv (fun h => by cases h),
                   fun h => by cases h⟩
          | fuelExhausted =>
            exact ⟨hinv, fun h => by cases h⟩
          | unsupported =>
            exact ⟨hinv, fun h => by cases h⟩

/-- Recursion Depth Guard Theorem:
    whenever `recDepth > 4096` (on cache miss and non-struct-eq non-identical ids),
    `isDefEqRaw` returns `.fuelExhausted` (`-1`), NEVER `.eqFalse` (`0`) or `.eqTrue` (`1`),
    and leaves the cache unmodified. -/
theorem thm_rec_depth_exceeded_fuel_exhausted
    (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b : Nat)
    (hne : a ≠ b)
    (hmiss : cacheGet cache (canonKey a b) = none)
    (hnstruct : structEqBounded 256 (arena a) (arena b) = false)
    (hdepth : recDepth > MAX_REC_DEPTH) :
    let res := isDefEqRaw Γ arena fuel recDepth cache a b
    res.1 = .fuelExhausted ∧
    res.1 ≠ .eqTrue ∧
    res.1 ≠ .eqFalse ∧
    res.1.toRawCode = -1 ∧
    res.2 = cache := by
  have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr hne
  have hres : isDefEqRaw Γ arena fuel recDepth cache a b = (.fuelExhausted, cache) := by
    unfold isDefEqRaw
    simp [hbeq, hmiss, hnstruct, hdepth]
  dsimp only
  rw [hres]
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h

/-- Out-of-Fragment Isolation Theorem:
    distinct out-of-fragment terms (`arena a = .other t1`, `arena b = .other t2`, `t1 ≠ t2`)
    with sufficient depth & fuel yield `.unsupported` (NEVER `.eqTrue` or `.eqFalse`) and do
    not pollute the cache. -/
theorem thm_unsupported_outcome
    (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b t1 t2 : Nat)
    (hne : a ≠ b)
    (hmiss : cacheGet cache (canonKey a b) = none)
    (hdepth : ¬ (recDepth > MAX_REC_DEPTH))
    (ha : arena a = .other t1)
    (hb : arena b = .other t2)
    (ht : t1 ≠ t2) :
    let res := isDefEqRaw Γ arena (fuel + 1) recDepth cache a b
    res.1 = .unsupported ∧
    res.1 ≠ .eqTrue ∧
    res.1 ≠ .eqFalse ∧
    res.2 = cache := by
  have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr hne
  have hstruct : structEqBounded 256 (arena a) (arena b) = false := by
    rw [ha, hb]; rfl
  have hne_expr : (FExpr.other t1 == FExpr.other t2) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    injection heq with hteq
    exact ht hteq
  have hcore : isDefEqCore Γ (fuel + 1) (arena a) (arena b) = .unsupported := by
    rw [ha, hb]
    unfold isDefEqCore
    simp [hne_expr, isUnsupported]
  have hres : isDefEqRaw Γ arena (fuel + 1) recDepth cache a b = (.unsupported, cache) := by
    unfold isDefEqRaw
    simp [hbeq, hmiss, hstruct, hdepth, hcore]
  dsimp only
  rw [hres]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · intro h; cases h
  · intro h; cases h

-- Concrete Executable Witnesses (Delta + Beta + Depth Guard)

private def demoEnv : FEnv
  | "idNat" => some (.lam (.const "Nat") (.bvar 0))
  | _       => none

private def demoArena : Nat → FExpr
  | 0 => .app (.const "idNat") (.fvar 7)
  | 1 => .fvar 7
  | 2 => .fvar 8
  | _ => .other 99

theorem thm_demo_delta_beta_eq_true :
    (isDefEqRaw demoEnv demoArena 8 0 [] 0 1).1 = .eqTrue := by
  decide

theorem thm_demo_distinct_fvar_eq_false :
    (isDefEqRaw demoEnv demoArena 8 0 [] 1 2).1 = .eqFalse := by
  decide

theorem thm_demo_depth_4097_fuel_exhausted :
    (isDefEqRaw demoEnv demoArena 8 4097 [] 0 1).1 = .fuelExhausted := by
  decide

/-!
## Wave L4 Extensions: Prefix-Capped Parallel Checking & Sealed Base/Overlay Arena

Machine-checked formalization of the two core Wave L4 kernel architectural invariants:
1. **Prefix-capped frozen environment lookup (`envLookupCapped`)** matches exact sequential
   export-order environment prefixes (`envLookupPrefix`), rejecting both self-references
   (`j = k`, circular proofs) and forward references (`j > k`) by construction.
2. **Sealed base + transient overlay arena (`SplitArena`)** isolates per-declaration
   transient allocations in `ext` without mutating the shared frozen `base`, preserving
   exact read semantics across push and O(1) rollback.
-/

/-- Indexed lookup returning `(decl_idx, body)` for the first entry matching `nm`. -/
def listFindIdxEntry (decls : List (String × Option FExpr)) (nm : String) :
    Option (Nat × Option FExpr) :=
  match decls with
  | [] => none
  | (n, b) :: rest =>
    if n == nm then
      some (0, b)
    else
      match listFindIdxEntry rest nm with
      | some (i, rb) => some (i + 1, rb)
      | none         => none

/-- Uniqueness invariant enforced by Phase 2a (`check_decl_common` duplicate-decl check). -/
def NoDupDeclNames : List (String × Option FExpr) → Prop
  | [] => True
  | (n, _) :: rest => (∀ p ∈ rest, p.1 ≠ n) ∧ NoDupDeclNames rest

/-- Sequential environment lookup at export step `k` (only declarations `0 .. k-1` exist). -/
def envLookupPrefix (decls : List (String × Option FExpr)) (k : Nat) : FEnv :=
  fun nm =>
    match listFindIdxEntry (decls.take k) nm with
    | some (_, b) => b
    | none        => none

/-- Parallel worker lookup on the full frozen environment capped at `env_visible_limit = k`
    (mirrors `KernelState.env_lookup_idx` returning `-1` whenever `didx >= env_visible_limit`). -/
def envLookupCapped (decls : List (String × Option FExpr)) (k : Nat) : FEnv :=
  fun nm =>
    match listFindIdxEntry decls nm with
    | some (idx, b) => if idx < k then b else none
    | none          => none

theorem thm_listFindIdxEntry_take_eq
    (decls : List (String × Option FExpr)) (k : Nat) (nm : String) :
    (match listFindIdxEntry (decls.take k) nm with
     | some (_, b) => b
     | none        => none) =
    (match listFindIdxEntry decls nm with
     | some (idx, b) => if idx < k then b else none
     | none          => none) := by
  induction decls generalizing k with
  | nil =>
    simp [listFindIdxEntry]
  | cons hd rest ih =>
    cases hd with
    | mk n b =>
      cases k with
      | zero =>
        simp only [List.take_zero, listFindIdxEntry]
        split <;> simp
      | succ k' =>
        simp only [List.take_succ_cons, listFindIdxEntry]
        by_cases hnm : (n == nm) = true
        · simp [hnm]
        · have hnmf : (n == nm) = false := Bool.eq_false_iff.mpr hnm
          simp only [hnmf, Bool.false_eq_true, ↓reduceIte]
          have hsub := ih k'
          cases h1 : listFindIdxEntry (rest.take k') nm <;>
          cases h2 : listFindIdxEntry rest nm
          · simp
          · rename_i p2
            cases p2 with
            | mk i2 b2 =>
              simp only [h1, h2] at hsub
              simp only [Nat.succ_lt_succ_iff]
              exact hsub
          · rename_i p1
            cases p1 with
            | mk i1 b1 =>
              simp only [h1, h2] at hsub
              exact hsub
          · rename_i p1 p2
            cases p1 with
            | mk i1 b1 =>
              cases p2 with
              | mk i2 b2 =>
                simp only [h1, h2] at hsub
                simp only [Nat.succ_lt_succ_iff]
                exact hsub

/-- Prefix-Capped Lookup Equivalence (`thm_capped_env_equiv_prefix`):
    looking up in the full frozen `Environment` with `env_visible_limit = k` is
    extensionally identical to looking up in the sequential prefix `decls.take k`. -/
theorem thm_capped_env_equiv_prefix
    (decls : List (String × Option FExpr)) (k : Nat) :
    envLookupCapped decls k = envLookupPrefix decls k := by
  funext nm
  unfold envLookupCapped envLookupPrefix
  exact (thm_listFindIdxEntry_take_eq decls k nm).symm

theorem thm_listFindIdxEntry_none_of_forall_ne
    (decls : List (String × Option FExpr)) (nm : String)
    (h : ∀ p ∈ decls, p.1 ≠ nm) :
    listFindIdxEntry decls nm = none := by
  induction decls with
  | nil => rfl
  | cons hd rest ih =>
    cases hd with
    | mk n b =>
      have hne : n ≠ nm := h (n, b) (List.mem_cons_self ..)
      have hbeq : (n == nm) = false := beq_eq_false_iff_ne.mpr hne
      simp only [listFindIdxEntry, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hrest : ∀ p ∈ rest, p.1 ≠ nm := fun p hp => h p (List.mem_cons_of_mem _ hp)
      rw [ih hrest]

theorem thm_listFindIdxEntry_at_index
    (decls : List (String × Option FExpr)) (j : Nat)
    (hj : j < decls.length)
    (hnodup : NoDupDeclNames decls) :
    listFindIdxEntry decls (decls[j]'hj).1 = some (j, (decls[j]'hj).2) := by
  induction decls generalizing j with
  | nil => cases hj
  | cons hd rest ih =>
    cases hd with
    | mk n b =>
      cases j with
      | zero =>
        simp [listFindIdxEntry]
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hmem : rest[j']'hj' ∈ rest := List.getElem_mem hj'
        have hne : (rest[j']'hj').1 ≠ n := hnodup.1 _ hmem
        have hbeq : (n == (rest[j']'hj').1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
        simp only [List.getElem_cons_succ, listFindIdxEntry, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih j' hj' hnodup.2]

/-- Circular-Proof & Forward-Reference Rejection (`thm_capped_env_rejects_self_and_forward`):
    under unique declaration names (`NoDupDeclNames`), any declaration at index `j ≥ k`
    (both self `j = k` and forward `j > k`) is strictly invisible (`none`) when checking
    declaration `k` in parallel! -/
theorem thm_capped_env_rejects_self_and_forward
    (decls : List (String × Option FExpr)) (k j : Nat)
    (hj : j < decls.length) (hjk : k ≤ j)
    (hnodup : NoDupDeclNames decls) :
    envLookupCapped decls k (decls[j]'hj).1 = none := by
  unfold envLookupCapped
  rw [thm_listFindIdxEntry_at_index decls j hj hnodup]
  have hnotlt : ¬ (j < k) := Nat.not_lt.mpr hjk
  simp [hnotlt]

/-- Parallel Definitional Equality Soundness (`thm_parallel_def_eq_equiv_seq`):
    a parallel worker verifying theorem `k` against the frozen full environment with
    `env_visible_limit = k` produces the exact same `isDefEqCore` outcome as sequential
    checking at step `k`, and any `.eqTrue` witnesses `DefEqSpec` in the prefix env. -/
theorem thm_parallel_def_eq_equiv_seq
    (decls : List (String × Option FExpr)) (k fuel : Nat) (a b : FExpr) :
    isDefEqCore (envLookupCapped decls k) fuel a b =
      isDefEqCore (envLookupPrefix decls k) fuel a b := by
  rw [thm_capped_env_equiv_prefix decls k]

theorem thm_parallel_def_eq_sound
    (decls : List (String × Option FExpr)) (k fuel : Nat) (a b : FExpr)
    (h : isDefEqCore (envLookupCapped decls k) fuel a b = .eqTrue) :
    DefEqSpec (envLookupPrefix decls k) a b := by
  rw [thm_capped_env_equiv_prefix decls k] at h
  exact thm_isDefEqCore_sound (envLookupPrefix decls k) fuel a b h

/-- Sealed Base + Transient Overlay Arena (`SplitArena`) modeling `ExprArena`
    (`nodes_raw` immutable base + `ext_raw` thread-local transient overlay). -/
structure SplitArena (α : Type) where
  base : List α
  ext  : List α

def SplitArena.len {α : Type} (a : SplitArena α) : Nat :=
  a.base.length + a.ext.length

def SplitArena.read {α : Type} (a : SplitArena α) (i : Nat) : Option α :=
  if i < a.base.length then a.base[i]? else a.ext[i - a.base.length]?

def SplitArena.push {α : Type} (a : SplitArena α) (v : α) : SplitArena α :=
  { base := a.base, ext := a.ext ++ [v] }

def SplitArena.rollback {α : Type} (a : SplitArena α) : SplitArena α :=
  { base := a.base, ext := [] }

/-- Pushing a transient node NEVER mutates the frozen `base` list. -/
theorem thm_split_arena_push_base_unchanged {α : Type} (a : SplitArena α) (v : α) :
    (a.push v).base = a.base :=
  rfl

/-- Pushing a transient node preserves every existing read at `i < a.len`. -/
theorem thm_split_arena_push_preserves_old {α : Type} (a : SplitArena α) (v : α)
    (i : Nat) (hi : i < a.len) :
    (a.push v).read i = a.read i := by
  unfold SplitArena.read SplitArena.push
  dsimp only
  by_cases hbase : i < a.base.length
  · simp [hbase]
  · simp only [hbase, ↓reduceIte]
    have hge : a.base.length ≤ i := Nat.le_of_not_lt hbase
    have hlt : i - a.base.length < a.ext.length := by
      unfold SplitArena.len at hi
      omega
    rw [List.getElem?_append_left hlt]

/-- Reading the newly pushed slot `a.len` returns `some v`. -/
theorem thm_split_arena_push_read_new {α : Type} (a : SplitArena α) (v : α) :
    (a.push v).read a.len = some v := by
  unfold SplitArena.read SplitArena.push SplitArena.len
  dsimp only
  have hnotlt : ¬ (a.base.length + a.ext.length < a.base.length) := by omega
  simp only [hnotlt, ↓reduceIte]
  have hsub : a.base.length + a.ext.length - a.base.length = a.ext.length := by omega
  rw [hsub]
  simp

/-- O(1) Rollback preserves every base read (`i < a.base.length`) and drops every
    transient read (`i ≥ a.base.length`). -/
theorem thm_split_arena_rollback_preserves_base {α : Type} (a : SplitArena α) (i : Nat)
    (hi : i < a.base.length) :
    a.rollback.read i = a.read i := by
  unfold SplitArena.read SplitArena.rollback
  simp [hi]

theorem thm_split_arena_rollback_drops_ext {α : Type} (a : SplitArena α) (i : Nat)
    (hi : a.base.length ≤ i) :
    a.rollback.read i = none := by
  unfold SplitArena.read SplitArena.rollback
  have hnotlt : ¬ (i < a.base.length) := Nat.not_lt.mpr hi
  simp [hnotlt]

/-!
## IR-1E Extensions: Guarded Symbolic-Nat Unfolding & O(1) Nat Offset Peeling Soundness

Machine-checked formalization of the two Phase `IR-1E` kernel invariants:
1. **Guarded Delta Unfolding Soundness (`thm_guarded_whnfStep_sound`, `thm_guarded_isDefEqCore_sound`)**:
   Restricting delta unfolding via an arbitrary boolean guard `allowUnfold` (modeling
   `reduce_nat_raw == -3` blocking unary `Nat.rec` expansion of large ground literals
   with symbolic arguments) NEVER introduces false definitional equalities: every `.eqTrue`
   result remains a valid derivation in `DefEqSpec`.
2. **Nat Offset Cancellation Soundness (`thm_nat_offset_cancel_sound`)**:
   Peeling a shared positive successor offset `m` from `Nat.succ^(k1 + m) a` and
   `Nat.succ^(k2 + m) b` (modeling `peel_nat_offset` in `lean_kernel/def_eq.taut`) is
   sound by iterated `DefEqSpec.app` congruence on `Nat.succ`.
-/

/-- Guarded single-step weak-head reduction: may decline to unfold a defined constant
    when `allowUnfold c = false` (e.g. `reduce_nat_raw` returning `-3` for large `NatVal`). -/
def whnfStepGuarded (Γ : FEnv) (allowUnfold : String → Bool) : FExpr → Option FExpr
  | .const c => if allowUnfold c then Γ c else none
  | .app (.lam _ body) arg => some (body.inst0 arg)
  | .app f a =>
    match whnfStepGuarded Γ allowUnfold f with
    | some f' => some (.app f' a)
    | none    => none
  | _ => none

theorem thm_guarded_whnfStep_sound (Γ : FEnv) (allowUnfold : String → Bool) (e e' : FExpr)
    (h : whnfStepGuarded Γ allowUnfold e = some e') :
    DefEqSpec Γ e e' := by
  induction e generalizing e' with
  | const c =>
    unfold whnfStepGuarded at h
    split at h
    · exact DefEqSpec.delta h
    · cases h
  | app f a ihf _ =>
    cases f with
    | lam ty body =>
      unfold whnfStepGuarded at h
      injection h with heq
      subst heq
      exact DefEqSpec.beta ty body a
    | sort _ => unfold whnfStepGuarded at h; cases h
    | bvar _ => unfold whnfStepGuarded at h; cases h
    | fvar _ => unfold whnfStepGuarded at h; cases h
    | const c =>
      unfold whnfStepGuarded at h
      simp only [whnfStepGuarded] at h
      cases hu : allowUnfold c with
      | false => simp [hu] at h
      | true =>
        simp only [hu, ↓reduceIte] at h
        cases hstep : Γ c with
        | none => simp [hstep] at h
        | some body =>
          simp only [hstep] at h
          injection h with heq
          subst heq
          exact DefEqSpec.app (DefEqSpec.delta hstep) (DefEqSpec.refl a)
    | app f1 a1 =>
      unfold whnfStepGuarded at h
      cases hstep : whnfStepGuarded Γ allowUnfold (.app f1 a1) with
      | none => simp [hstep] at h
      | some f' =>
        simp only [hstep] at h
        injection h with heq
        subst heq
        exact DefEqSpec.app (ihf f' hstep) (DefEqSpec.refl a)
    | forallE _ _ => unfold whnfStepGuarded at h; cases h
    | other _ => unfold whnfStepGuarded at h; cases h
  | sort _ => unfold whnfStepGuarded at h; cases h
  | bvar _ => unfold whnfStepGuarded at h; cases h
  | fvar _ => unfold whnfStepGuarded at h; cases h
  | lam _ _ => unfold whnfStepGuarded at h; cases h
  | forallE _ _ => unfold whnfStepGuarded at h; cases h
  | other _ => unfold whnfStepGuarded at h; cases h

/-- Fuel-bounded core definitional equality checker using guarded weak-head reduction. -/
def isDefEqCoreGuarded (Γ : FEnv) (allowUnfold : String → Bool) :
    Nat → FExpr → FExpr → DefEqOutcome
  | 0, _, _ => .fuelExhausted
  | fuel + 1, a, b =>
    if a == b then
      .eqTrue
    else if isUnsupported a || isUnsupported b then
      .unsupported
    else
      match whnfStepGuarded Γ allowUnfold a with
      | some a' => isDefEqCoreGuarded Γ allowUnfold fuel a' b
      | none =>
        match whnfStepGuarded Γ allowUnfold b with
        | some b' => isDefEqCoreGuarded Γ allowUnfold fuel a b'
        | none =>
          match a, b with
          | .app f1 a1, .app f2 a2 =>
            match isDefEqCoreGuarded Γ allowUnfold fuel f1 f2 with
            | .eqTrue => isDefEqCoreGuarded Γ allowUnfold fuel a1 a2
            | other   => other
          | .lam t1 b1, .lam t2 b2 =>
            match isDefEqCoreGuarded Γ allowUnfold fuel t1 t2 with
            | .eqTrue => isDefEqCoreGuarded Γ allowUnfold fuel b1 b2
            | other   => other
          | .forallE t1 b1, .forallE t2 b2 =>
            match isDefEqCoreGuarded Γ allowUnfold fuel t1 t2 with
            | .eqTrue => isDefEqCoreGuarded Γ allowUnfold fuel b1 b2
            | other   => other
          | _, _ => .eqFalse

/-- Guarded Unfolding Soundness (`thm_guarded_isDefEqCore_sound`):
    blocking delta unfolding of arbitrary constants (such as large-`NatVal` `Nat.*` primitives)
    ALWAYS remains sound with respect to the declarative `DefEqSpec`. -/
theorem thm_guarded_isDefEqCore_sound (Γ : FEnv) (allowUnfold : String → Bool)
    (fuel : Nat) (a b : FExpr)
    (h : isDefEqCoreGuarded Γ allowUnfold fuel a b = .eqTrue) :
    DefEqSpec Γ a b := by
  induction fuel generalizing a b with
  | zero =>
    unfold isDefEqCoreGuarded at h
    cases h
  | succ f ih =>
    unfold isDefEqCoreGuarded at h
    split at h
    · rename_i heq
      have hab : a = b := beq_iff_eq.mp heq
      subst hab
      exact DefEqSpec.refl a
    · split at h
      · cases h
      · cases ha : whnfStepGuarded Γ allowUnfold a with
        | some a' =>
          simp only [ha] at h
          exact DefEqSpec.trans (thm_guarded_whnfStep_sound Γ allowUnfold a a' ha) (ih a' b h)
        | none =>
          simp only [ha] at h
          cases hb : whnfStepGuarded Γ allowUnfold b with
          | some b' =>
            simp only [hb] at h
            exact DefEqSpec.trans (ih a b' h)
              (DefEqSpec.symm (thm_guarded_whnfStep_sound Γ allowUnfold b b' hb))
          | none =>
            simp only [hb] at h
            cases a with
            | app f1 a1 =>
              cases b with
              | app f2 a2 =>
                simp only at h
                cases h1 : isDefEqCoreGuarded Γ allowUnfold f f1 f2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.app (ih f1 f2 h1) (ih a1 a2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | lam t1 b1 =>
              cases b with
              | lam t2 b2 =>
                simp only at h
                cases h1 : isDefEqCoreGuarded Γ allowUnfold f t1 t2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.lam (ih t1 t2 h1) (ih b1 b2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | forallE t1 b1 =>
              cases b with
              | forallE t2 b2 =>
                simp only at h
                cases h1 : isDefEqCoreGuarded Γ allowUnfold f t1 t2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.forallE (ih t1 t2 h1) (ih b1 b2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | _ => cases h

/-- Iterated `Nat.succ` wrapper modeling `Nat.add base k =_def Nat.succ^k base`. -/
def natSuccN : Nat → FExpr → FExpr
  | 0, x => x
  | k + 1, x => .app (.const "Nat.succ") (natSuccN k x)

theorem thm_natSuccN_add (k m : Nat) (x : FExpr) :
    natSuccN (k + m) x = natSuccN m (natSuccN k x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change FExpr.app (FExpr.const "Nat.succ") (natSuccN (k + m) x) =
      FExpr.app (FExpr.const "Nat.succ") (natSuccN m (natSuccN k x))
    rw [ih]

theorem thm_natSuccN_congr (Γ : FEnv) (m : Nat) (a b : FExpr)
    (h : DefEqSpec Γ a b) :
    DefEqSpec Γ (natSuccN m a) (natSuccN m b) := by
  induction m with
  | zero => exact h
  | succ m ih => exact DefEqSpec.app (DefEqSpec.refl (.const "Nat.succ")) ih

/-- O(1) Nat Offset Cancellation Soundness (`thm_nat_offset_cancel_sound`):
    whenever `rem_a = k1 - m` and `rem_b = k2 - m` with `m ≤ k1` and `m ≤ k2`
    (in particular `m = min k1 k2`), proving `DefEqSpec Γ (natSuccN rem_a a) (natSuccN rem_b b)`
    soundly establishes `DefEqSpec Γ (natSuccN k1 a) (natSuccN k2 b)`. -/
theorem thm_nat_offset_cancel_sound (Γ : FEnv) (k1 k2 m : Nat) (a b : FExpr)
    (hm1 : m ≤ k1) (hm2 : m ≤ k2)
    (hrem : DefEqSpec Γ (natSuccN (k1 - m) a) (natSuccN (k2 - m) b)) :
    DefEqSpec Γ (natSuccN k1 a) (natSuccN k2 b) := by
  have hk1 : (k1 - m) + m = k1 := Nat.sub_add_cancel hm1
  have hk2 : (k2 - m) + m = k2 := Nat.sub_add_cancel hm2
  rw [← hk1, ← hk2, thm_natSuccN_add, thm_natSuccN_add]
  exact thm_natSuccN_congr Γ m _ _ hrem

/-!
## IR-1E Step 2 Mirrored-Model Soundness Invariants (S-3 Honest Scope)

**Model-vs-Code Boundary (S-3)**: The theorems below are machine-checked (`0 sorry`,
standard Lean 4 axioms only) over the **mirrored Lean 4 model** (`FExpr`, `List FExpr`)
and are NOT a direct extraction of the active `.taut` kernel code (`lean_kernel/expr.taut`,
`lean_kernel/expr_ops.taut`, `lean_kernel/typecheck.taut`). Runtime equivalence of the
active `.taut` implementation is tested separately via `taut check` contracts and 3-backend
unit/differential tests.
-/

/-- Mirrored metavariable FVar threshold matching `MVAR_FVAR_BASE` in `lean_meta/mctx.taut`
    and `FLAG_HAS_MVAR_I` (`>= 1073741824`) in `lean_kernel/expr.taut`. -/
def MVAR_FVAR_BASE : Nat := 1073741824

/-- Mirrored `has_mvar` bit-5 propagation (`FLAG_HAS_MVAR_I`, `FLAG_PROPAGATE_MASK = 35`). -/
def FExpr.hasMVar : FExpr → Bool
  | .sort _       => false
  | .bvar _       => false
  | .fvar id      => decide (id ≥ MVAR_FVAR_BASE)
  | .const _      => false
  | .app f a      => f.hasMVar || a.hasMVar
  | .lam ty bd    => ty.hasMVar || bd.hasMVar
  | .forallE ty b => ty.hasMVar || b.hasMVar
  | .other _      => false

/-- Mirrored metavariable substitution (`MetavarContext.instantiate_mvars`) applying `σ`
    exclusively to metavariable FVars (`id ≥ MVAR_FVAR_BASE`). -/
def FExpr.instMVars (σ : Nat → Option FExpr) : FExpr → FExpr
  | .sort u       => .sort u
  | .bvar i       => .bvar i
  | .fvar id      =>
    if id ≥ MVAR_FVAR_BASE then
      match σ id with
      | some e' => e'
      | none    => .fvar id
    else .fvar id
  | .const n      => .const n
  | .app f a      => .app (f.instMVars σ) (a.instMVars σ)
  | .lam ty bd    => .lam (ty.instMVars σ) (bd.instMVars σ)
  | .forallE ty b => .forallE (ty.instMVars σ) (b.instMVars σ)
  | .other tag    => .other tag

/-- Mirrored-Model Soundness of O(1) `has_mvar == false` Short-Circuit:
    whenever `e.hasMVar = false`, metavariable instantiation `e.instMVars σ` is
    provably the identity `e` for every metavariable assignment `σ`. -/
theorem thm_hasMVar_false_inst_id (σ : Nat → Option FExpr) (e : FExpr)
    (h : e.hasMVar = false) :
    e.instMVars σ = e := by
  induction e with
  | sort _ => rfl
  | bvar _ => rfl
  | fvar id =>
    unfold FExpr.hasMVar at h
    unfold FExpr.instMVars
    have hlt : ¬ (id ≥ MVAR_FVAR_BASE) := by
      intro hge
      rw [decide_eq_true hge] at h
      cases h
    simp [hlt]
  | const _ => rfl
  | app f a ihf iha =>
    unfold FExpr.hasMVar at h
    simp only [Bool.or_eq_false_iff] at h
    unfold FExpr.instMVars
    rw [ihf h.1, iha h.2]
  | lam ty bd iht ihb =>
    unfold FExpr.hasMVar at h
    simp only [Bool.or_eq_false_iff] at h
    unfold FExpr.instMVars
    rw [iht h.1, ihb h.2]
  | forallE ty bd iht ihb =>
    unfold FExpr.hasMVar at h
    simp only [Bool.or_eq_false_iff] at h
    unfold FExpr.instMVars
    rw [iht h.1, ihb h.2]
  | other _ => rfl

/-- Mirrored `ExprScratchMark` rollback on an append-only expression arena:
    truncating `base ++ scratch` back to watermark `base.length` restores the exact
    committed prefix `base`. -/
theorem thm_scratch_restore_exact (base scratch : List FExpr) :
    (base ++ scratch).take base.length = base := by
  induction base with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs ++ scratch).take xs.length = x :: xs
    rw [ih]

/-- Mirrored-Model Soundness of `ExprScratchMark` Rollback Lookup Preservation:
    every committed `ExprId` index `i < base.length` preserves its exact arena entry
    after scratch allocation and watermark rollback (`restore_scratch`). -/
theorem thm_scratch_restore_preserves_prefix (base scratch : List FExpr) (i : Nat) :
    ((base ++ scratch).take base.length)[i]? = base[i]? := by
  rw [thm_scratch_restore_exact]

/-!
## S-3 Real-Kernel Soundness Binding: Epoch-Bound Production `isDefEq`, Fuel-Exhaustion
## Immunity, and Zero-Trust-Bypass `.tolean` Loader Soundness

Formalizes the exact production guards statically enforced via `requires`/`ensures` in:
- `lean_kernel/env.taut` (`Environment.epoch`, `LocalCtx.epoch`, `KernelState.sync_cache_epoch`)
- `lean_kernel/def_eq.taut` (`expr_in_bounds_and_valid`, `def_eq_cache_record`, `is_def_eq_raw`)
- `lean_front/tolean_decode.taut` & `lean_front/tolean_cache.taut` (`tolean_decode_and_check`,
  length-prefixed `tolean_module_cache_key`, zero-axiom prelude guard, atomic rollback).
-/

/-- Production cache-epoch stamp `(envEpoch, visLimit, lctxEpoch)` mirroring
    `(self.env.epoch, self.env_visible_limit, self.lctx.epoch)` in `lean_kernel/env.taut`. -/
structure CacheEpoch where
  envEpoch  : Nat
  visLimit  : Int
  lctxEpoch : Nat
  deriving DecidableEq

/-- Production epoch-stamped cache mirroring `KernelState.def_eq_cache` + epoch stamps. -/
structure EpochDefEqCache where
  entries : DefEqCache
  stamp   : CacheEpoch

/-- O(1) epoch synchronization mirroring `KernelState.sync_cache_epoch` (`lean_kernel/env.taut`):
    clears the cache whenever any component of `(envEpoch, visLimit, lctxEpoch)` changed. -/
def syncCacheEpoch (cur : CacheEpoch) (c : EpochDefEqCache) : EpochDefEqCache :=
  if c.stamp == cur then c else { entries := [], stamp := cur }

/-- Epoch-scoped cache soundness invariant: whenever `c.stamp = cur`, every cached `.eqTrue`
    entry witnesses `DefEqSpec Γ (arena k1) (arena k2)`. When `c.stamp ≠ cur`, `c` is stale
    and will be cleared by `syncCacheEpoch cur c` before any lookup. -/
def EpochCacheSound (Γ : FEnv) (arena : Nat → FExpr) (cur : CacheEpoch)
    (c : EpochDefEqCache) : Prop :=
  c.stamp = cur → CacheSound Γ arena c.entries

theorem thm_syncCacheEpoch_sound (Γ : FEnv) (arena : Nat → FExpr)
    (cur : CacheEpoch) (c : EpochDefEqCache)
    (hinv : EpochCacheSound Γ arena cur c) :
    (syncCacheEpoch cur c).stamp = cur ∧
    CacheSound Γ arena (syncCacheEpoch cur c).entries := by
  unfold syncCacheEpoch
  by_cases heq : (c.stamp == cur) = true
  · simp only [heq, ↓reduceIte]
    have hst : c.stamp = cur := beq_iff_eq.mp heq
    exact ⟨hst, hinv hst⟩
  · have hne : (c.stamp == cur) = false := Bool.eq_false_iff.mpr heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    intro k1 k2 hget
    cases hget

/-- Cross-environment / rollback / visibility-cap cache isolation:
    if a cache was populated at epoch `oldEpoch ≠ newEpoch` (for example, before
    `Environment.rollback_to`, `Environment.add_entry`, `env_visible_limit` change, or
    `LocalCtx.reset`), `syncCacheEpoch newEpoch` ALWAYS clears it and produces a sound
    empty cache under ANY new environment `Γ2`! -/
theorem thm_epoch_mismatch_invalidates_stale_cache
    (Γ2 : FEnv) (arena : Nat → FExpr)
    (oldEpoch newEpoch : CacheEpoch) (entries : DefEqCache)
    (hne : oldEpoch ≠ newEpoch) :
    let c' := syncCacheEpoch newEpoch { entries := entries, stamp := oldEpoch }
    c'.entries = [] ∧ c'.stamp = newEpoch ∧ CacheSound Γ2 arena c'.entries := by
  have hbeq : (oldEpoch == newEpoch) = false := beq_eq_false_iff_ne.mpr hne
  dsimp only
  unfold syncCacheEpoch
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, ?_⟩
  intro k1 k2 hget
  cases hget

/-- Production-bound `isDefEqProd` mirroring `lean_kernel/def_eq.taut::is_def_eq_raw`:
    1. Synchronizes cache epoch against `cur` (`sync_cache_epoch`).
    2. Fails closed (`unsupported`) on out-of-bounds `ExprId` (`a ≥ numNodes ∨ b ≥ numNodes`)
       or out-of-fragment tags (`expr_in_bounds_and_valid`), NEVER returning `eqTrue` or caching.
    3. Delegates to `isDefEqRaw` (bounded struct-eq, `recDepth > 4096` fuel guard, core check),
       re-stamping the verified cache with `cur`. -/
def isDefEqProd (Γ : FEnv) (arena : Nat → FExpr) (numNodes fuel recDepth : Nat)
    (cur : CacheEpoch) (cache : EpochDefEqCache) (a b : Nat) :
    DefEqOutcome × EpochDefEqCache :=
  let sc := syncCacheEpoch cur cache
  if a ≥ numNodes || b ≥ numNodes || isUnsupported (arena a) || isUnsupported (arena b) then
    (.unsupported, sc)
  else
    let r := isDefEqRaw Γ arena fuel recDepth sc.entries a b
    (r.1, { entries := r.2, stamp := cur })

/-- Production `accept_implies_derives` (`thm_prod_accept_implies_derives`):
    whenever `isDefEqProd` accepts (`.eqTrue` / raw code `1`), BOTH:
    1. `a < numNodes ∧ b < numNodes` (valid in-bounds arena nodes),
    2. `DefEqSpec Γ (arena a) (arena b)` holds declaratively, AND
    3. the output `EpochDefEqCache` preserves `EpochCacheSound Γ arena cur`! -/
theorem thm_prod_accept_implies_derives
    (Γ : FEnv) (arena : Nat → FExpr) (numNodes fuel recDepth : Nat)
    (cur : CacheEpoch) (cache : EpochDefEqCache) (a b : Nat)
    (hinv : EpochCacheSound Γ arena cur cache) :
    let res := isDefEqProd Γ arena numNodes fuel recDepth cur cache a b
    EpochCacheSound Γ arena cur res.2 ∧
    (res.1 = .eqTrue → a < numNodes ∧ b < numNodes ∧ DefEqSpec Γ (arena a) (arena b)) := by
  dsimp only
  unfold isDefEqProd
  have hsync := thm_syncCacheEpoch_sound Γ arena cur cache hinv
  by_cases hbad : (a ≥ numNodes || b ≥ numNodes || isUnsupported (arena a) || isUnsupported (arena b)) = true
  · simp only [hbad, ↓reduceIte]
    exact ⟨fun _ => hsync.2, fun h => by cases h⟩
  · have hbadf : (a ≥ numNodes || b ≥ numNodes || isUnsupported (arena a) || isUnsupported (arena b)) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
    have hcore := thm_cached_def_eq_sound Γ arena fuel recDepth (syncCacheEpoch cur cache).entries a b hsync.2
    refine ⟨fun _ => hcore.1, ?_⟩
    intro heq
    have ha_lt : a < numNodes := by
      by_cases hlt : a < numNodes
      · exact hlt
      · have hge : a ≥ numNodes := Nat.le_of_not_lt hlt
        have hdec : decide (a ≥ numNodes) = true := decide_eq_true hge
        simp [hdec] at hbadf
    have hb_lt : b < numNodes := by
      by_cases hlt : b < numNodes
      · exact hlt
      · have hge : b ≥ numNodes := Nat.le_of_not_lt hlt
        have hdec : decide (b ≥ numNodes) = true := decide_eq_true hge
        simp [hdec] at hbadf
    exact ⟨ha_lt, hb_lt, hcore.2 heq⟩

/-- Cache-Poisoning Immunity (`thm_prod_fuel_exhaustion_no_poison`):
    when recursion depth exceeds `MAX_REC_DEPTH`, `isDefEqProd` returns `.fuelExhausted`
    (never `.eqTrue` or `.eqFalse`), leaves the synchronized cache entries UNCHANGED,
    and preserves `EpochCacheSound` so subsequent queries at `recDepth = 0` are unaffected. -/
theorem thm_prod_fuel_exhaustion_no_poison
    (Γ : FEnv) (arena : Nat → FExpr) (numNodes fuel recDepth : Nat)
    (cur : CacheEpoch) (cache : EpochDefEqCache) (a b : Nat)
    (hinv : EpochCacheSound Γ arena cur cache)
    (ha_lt : a < numNodes) (hb_lt : b < numNodes)
    (ha_ok : isUnsupported (arena a) = false) (hb_ok : isUnsupported (arena b) = false)
    (hne : a ≠ b)
    (hmiss : cacheGet (syncCacheEpoch cur cache).entries (canonKey a b) = none)
    (hnstruct : structEqBounded 256 (arena a) (arena b) = false)
    (hdepth : recDepth > MAX_REC_DEPTH) :
    let sc := syncCacheEpoch cur cache
    let res := isDefEqProd Γ arena numNodes fuel recDepth cur cache a b
    res.1 = .fuelExhausted ∧
    res.1 ≠ .eqTrue ∧
    res.1 ≠ .eqFalse ∧
    res.2.entries = sc.entries ∧
    EpochCacheSound Γ arena cur res.2 := by
  have hnot_a : decide (a ≥ numNodes) = false := decide_eq_false (Nat.not_le.mpr ha_lt)
  have hnot_b : decide (b ≥ numNodes) = false := decide_eq_false (Nat.not_le.mpr hb_lt)
  have hsync := thm_syncCacheEpoch_sound Γ arena cur cache hinv
  have hraw := thm_rec_depth_exceeded_fuel_exhausted Γ arena fuel recDepth
    (syncCacheEpoch cur cache).entries a b hne hmiss hnstruct hdepth
  dsimp only
  unfold isDefEqProd
  simp only [hnot_a, hnot_b, ha_ok, hb_ok, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2.2, fun _ => by rw [hraw.2.2.2.2]; exact hsync.2⟩

/-- Out-of-Bounds `ExprId` Isolation (`thm_prod_oob_fails_closed`):
    any query with `a ≥ numNodes ∨ b ≥ numNodes` (even when `a = b`!) returns `.unsupported`,
    NEVER `.eqTrue`, and preserves `EpochCacheSound`. -/
theorem thm_prod_oob_fails_closed
    (Γ : FEnv) (arena : Nat → FExpr) (numNodes fuel recDepth : Nat)
    (cur : CacheEpoch) (cache : EpochDefEqCache) (a b : Nat)
    (hinv : EpochCacheSound Γ arena cur cache)
    (hoob : a ≥ numNodes ∨ b ≥ numNodes) :
    let res := isDefEqProd Γ arena numNodes fuel recDepth cur cache a b
    res.1 = .unsupported ∧ res.1 ≠ .eqTrue ∧ EpochCacheSound Γ arena cur res.2 := by
  have hsync := thm_syncCacheEpoch_sound Γ arena cur cache hinv
  have hcond : (a ≥ numNodes || b ≥ numNodes || isUnsupported (arena a) || isUnsupported (arena b)) = true := by
    cases hoob with
    | inl ha => simp [decide_eq_true ha]
    | inr hb => simp [decide_eq_true hb]
  dsimp only
  unfold isDefEqProd
  simp only [hcond, ↓reduceIte]
  refine ⟨trivial, ?_, fun _ => hsync.2⟩
  intro h; cases h

-- =========================================================================
-- `.tolean` Digest, Trust-Policy Binding & Zero-Trust-Bypass Replay Soundness
-- =========================================================================

/-- Abstract declaration item replayed from a `.tolean` `D` section. -/
inductive ToleanDecl where
  | axiomDecl (name : String)
  | termDecl  (name : String) (valid : Bool) (usedAxioms : List String)
  deriving DecidableEq

/-- Abstract `.tolean` artifact mirroring `TOLEAN1` header (`K`, `S`) + payload (`M`, `D`). -/
structure ToleanArtifact where
  magicOk      : Bool
  headerKey    : String
  headerDigest : String
  payloadId    : String
  reqQuot      : Bool
  reqClassical : Bool
  decls        : List ToleanDecl
  deriving DecidableEq

/-- Declarative validity of a replayed `.tolean` declaration under `isPrelude` and `permitted`. -/
def ToleanDeclValid (isPrelude : Bool) (permitted : String → Bool) : ToleanDecl → Prop
  | .axiomDecl nm => isPrelude = false ∧ permitted nm = true
  | .termDecl _ valid used =>
      valid = true ∧ (∀ ax ∈ used, isPrelude = false ∧ permitted ax = true)

def checkAxiomList (isPrelude : Bool) (permitted : String → Bool) : List String → Bool
  | [] => true
  | ax :: rest => (!isPrelude) && permitted ax && checkAxiomList isPrelude permitted rest

theorem thm_checkAxiomList_sound (isPrelude : Bool) (permitted : String → Bool)
    (axs : List String) (h : checkAxiomList isPrelude permitted axs = true) :
    ∀ ax ∈ axs, isPrelude = false ∧ permitted ax = true := by
  induction axs with
  | nil =>
    intro ax hm
    cases hm
  | cons a rest ih =>
    unfold checkAxiomList at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    intro ax hm
    cases hm with
    | head => exact ⟨h.1.1, h.1.2⟩
    | tail _ hmem => exact ih h.2 ax hmem

/-- Mirrors `Elaborator.tolean_replay_payload` kernel replay + axiom audit with atomic rollback. -/
def replayToleanDecls (isPrelude : Bool) (permitted : String → Bool)
    (env : List ToleanDecl) : List ToleanDecl → Option (List ToleanDecl)
  | [] => some env
  | d :: rest =>
    match d with
    | .axiomDecl nm =>
      if isPrelude || !permitted nm then none
      else replayToleanDecls isPrelude permitted (d :: env) rest
    | .termDecl _ valid used =>
      if !valid || !checkAxiomList isPrelude permitted used then none
      else replayToleanDecls isPrelude permitted (d :: env) rest

theorem thm_replayToleanDecls_sound (isPrelude : Bool) (permitted : String → Bool)
    (env ds env' : List ToleanDecl)
    (h : replayToleanDecls isPrelude permitted env ds = some env') :
    ∀ d ∈ ds, ToleanDeclValid isPrelude permitted d := by
  induction ds generalizing env with
  | nil =>
    intro d hm
    cases hm
  | cons d rest ih =>
    unfold replayToleanDecls at h
    cases d with
    | axiomDecl nm =>
      simp only at h
      by_cases hbad : (isPrelude || !permitted nm) = true
      · simp [hbad] at h
      · have hok : (isPrelude || !permitted nm) = false := Bool.eq_false_iff.mpr hbad
        simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
        have hpre : isPrelude = false := by
          cases isPrelude
          · rfl
          · simp at hok
        have hperm : permitted nm = true := by
          cases hp : permitted nm
          · simp [hp] at hok
          · rfl
        intro x hx
        cases hx with
        | head => exact ⟨hpre, hperm⟩
        | tail _ hmem => exact ih (ToleanDecl.axiomDecl nm :: env) h x hmem
    | termDecl nm valid used =>
      simp only at h
      by_cases hbad : (!valid || !checkAxiomList isPrelude permitted used) = true
      · simp [hbad] at h
      · have hok : (!valid || !checkAxiomList isPrelude permitted used) = false :=
          Bool.eq_false_iff.mpr hbad
        simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
        have hval : valid = true := by
          cases valid
          · simp at hok
          · rfl
        have haxs : checkAxiomList isPrelude permitted used = true := by
          cases ha : checkAxiomList isPrelude permitted used
          · simp [ha] at hok
          · rfl
        intro x hx
        cases hx with
        | head => exact ⟨hval, thm_checkAxiomList_sound isPrelude permitted used haxs⟩
        | tail _ hmem => exact ih (ToleanDecl.termDecl nm valid used :: env) h x hmem

/-- Mirrors `Elaborator.tolean_decode_and_check` (`lean_front/tolean_decode.taut`):
    authenticates magic, expected cache key, SHA-256 payload digest, prelude 0-axiom
    guard (`reqQuot`/`reqClassical` forbidden in preludes), and replays every declaration
    through `lean_kernel` with atomic rollback to `env` on any rejection. -/
def toleanDecodeAndCheck (hashFn : String → String)
    (expectedKey : String) (isPrelude : Bool) (permitted : String → Bool)
    (env : List ToleanDecl) (art : ToleanArtifact) :
    Bool × List ToleanDecl :=
  if !art.magicOk then (false, env)
  else if art.headerKey != expectedKey then (false, env)
  else if art.headerDigest != hashFn art.payloadId then (false, env)
  else if isPrelude && (art.reqQuot || art.reqClassical) then (false, env)
  else
    match replayToleanDecls isPrelude permitted env art.decls with
    | some env' => (true, env')
    | none      => (false, env)

/-- Zero-Trust-Bypass `.tolean` Acceptance Soundness (`thm_tolean_accept_implies_verified`):
    if `toleanDecodeAndCheck` returns `true`, then:
    1. header magic is valid, `art.headerKey = expectedKey`, `art.headerDigest = hashFn art.payloadId`,
    2. if `isPrelude = true`, neither `Quot` nor `Classical` axioms were requested, AND
    3. EVERY replayed declaration satisfies `ToleanDeclValid isPrelude permitted` (kernel-checked
       and axiom-budget compliant; zero trust bypass even on validly re-hashed payloads!). -/
theorem thm_tolean_accept_implies_verified (hashFn : String → String)
    (expectedKey : String) (isPrelude : Bool) (permitted : String → Bool)
    (env : List ToleanDecl) (art : ToleanArtifact)
    (hacc : (toleanDecodeAndCheck hashFn expectedKey isPrelude permitted env art).1 = true) :
    art.magicOk = true ∧
    art.headerKey = expectedKey ∧
    art.headerDigest = hashFn art.payloadId ∧
    (isPrelude = true → art.reqQuot = false ∧ art.reqClassical = false) ∧
    (∀ d ∈ art.decls, ToleanDeclValid isPrelude permitted d) := by
  unfold toleanDecodeAndCheck at hacc
  cases hm : art.magicOk
  · simp [hm] at hacc
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
    by_cases hk : (art.headerKey != expectedKey) = true
    · simp [hk] at hacc
    · have hkf : (art.headerKey != expectedKey) = false := Bool.eq_false_iff.mpr hk
      have hkeq : art.headerKey = expectedKey := by
        unfold bne at hkf
        cases hbeq : (art.headerKey == expectedKey)
        · simp [hbeq] at hkf
        · exact beq_iff_eq.mp hbeq
      simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hacc
      by_cases hd : (art.headerDigest != hashFn art.payloadId) = true
      · simp [hd] at hacc
      · have hdf : (art.headerDigest != hashFn art.payloadId) = false := Bool.eq_false_iff.mpr hd
        have hdeq : art.headerDigest = hashFn art.payloadId := by
          unfold bne at hdf
          cases hbeq : (art.headerDigest == hashFn art.payloadId)
          · simp [hbeq] at hdf
          · exact beq_iff_eq.mp hbeq
        simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hacc
        by_cases hp : (isPrelude && (art.reqQuot || art.reqClassical)) = true
        · simp [hp] at hacc
        · have hpf : (isPrelude && (art.reqQuot || art.reqClassical)) = false :=
            Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hacc
          cases hrep : replayToleanDecls isPrelude permitted env art.decls with
          | none => simp [hrep] at hacc
          | some env' =>
            have hpre_ok : isPrelude = true → art.reqQuot = false ∧ art.reqClassical = false := by
              intro hpt
              rw [hpt] at hpf
              cases hq : art.reqQuot <;> cases hc : art.reqClassical
              · exact ⟨rfl, rfl⟩
              · simp [hq, hc] at hpf
              · simp [hq, hc] at hpf
              · simp [hq, hc] at hpf
            exact ⟨rfl, hkeq, hdeq, hpre_ok, thm_replayToleanDecls_sound isPrelude permitted env art.decls env' hrep⟩

/-- Atomic Rollback Theorem (`thm_tolean_reject_preserves_env`):
    whenever `toleanDecodeAndCheck` rejects (`res.1 = false`), the environment is
    identically unchanged (`res.2 = env`). -/
theorem thm_tolean_reject_preserves_env (hashFn : String → String)
    (expectedKey : String) (isPrelude : Bool) (permitted : String → Bool)
    (env : List ToleanDecl) (art : ToleanArtifact)
    (hrej : (toleanDecodeAndCheck hashFn expectedKey isPrelude permitted env art).1 = false) :
    (toleanDecodeAndCheck hashFn expectedKey isPrelude permitted env art).2 = env := by
  unfold toleanDecodeAndCheck at hrej ⊢
  cases hm : art.magicOk
  · simp
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
    by_cases hk : (art.headerKey != expectedKey) = true
    · simp [hk]
    · have hkf : (art.headerKey != expectedKey) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
      by_cases hd : (art.headerDigest != hashFn art.payloadId) = true
      · simp [hd]
      · have hdf : (art.headerDigest != hashFn art.payloadId) = false := Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
        by_cases hp : (isPrelude && (art.reqQuot || art.reqClassical)) = true
        · simp [hp]
        · have hpf : (isPrelude && (art.reqQuot || art.reqClassical)) = false :=
            Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hrej ⊢
          cases hrep : replayToleanDecls isPrelude permitted env art.decls with
          | none => simp
          | some env' => simp [hrep] at hrej

-- =========================================================================
-- Executable Differential Cross-Check Vectors (Lean `#eval` <-> `taut-lean`)
-- =========================================================================

/-- Canonical 10-case executable differential reference shared verbatim with
    `tests/kernel_soundness_binding_test.taut::test_differential_cross_check_matches_lean4_spec`:
    every verdict code (`1=eqTrue, 0=eqFalse/reject, -1=fuelExhausted, -2=unsupported/OOB`)
    is cross-checked identically across official Lean 4.36.0 `#eval` and production `KernelState`. -/
private def diffEnv1 : FEnv
  | "idNat" => some (.lam (.const "Nat") (.bvar 0))
  | "MutC"  => some (.const "One")
  | _       => none

private def diffEnv2 : FEnv
  | "idNat" => some (.lam (.const "Nat") (.bvar 0))
  | "MutC"  => some (.const "Two")
  | _       => none

private def diffEnvHidden : FEnv
  | "idNat" => some (.lam (.const "Nat") (.bvar 0))
  | _       => none

private def diffArena : Nat → FExpr
  | 0 => .app (.const "idNat") (.fvar 7)
  | 1 => .fvar 7
  | 2 => .fvar 8
  | 3 => .const "MutC"
  | 4 => .const "One"
  | 5 => .const "Two"
  | _ => .other 99

def defEqDiffVerdicts : List (String × Int) :=
  let ep0 : CacheEpoch := { envEpoch := 1, visLimit := -1, lctxEpoch := 0 }
  let ep1 : CacheEpoch := { envEpoch := 2, visLimit := -1, lctxEpoch := 0 }
  let epVis : CacheEpoch := { envEpoch := 2, visLimit := 3, lctxEpoch := 0 }
  let epLctx : CacheEpoch := { envEpoch := 2, visLimit := -1, lctxEpoch := 1 }
  let emptyC : EpochDefEqCache := { entries := [], stamp := ep0 }
  let r1 := isDefEqProd diffEnv1 diffArena 6 8 0 ep0 emptyC 1 1
  let r2 := isDefEqProd diffEnv1 diffArena 6 8 0 ep0 emptyC 0 1
  let r3 := isDefEqProd diffEnv1 diffArena 6 8 0 ep0 emptyC 1 2
  let r4 := isDefEqProd diffEnv1 diffArena 6 8 4097 ep0 emptyC 0 1
  let r5 := isDefEqProd diffEnv1 diffArena 6 8 0 ep0 r4.2 0 1
  let r6 := isDefEqProd diffEnv1 diffArena 6 8 0 ep0 emptyC 16 16
  let rMut1 := isDefEqProd diffEnv1 diffArena 6 8 0 ep0 emptyC 3 4
  let r7 := isDefEqProd diffEnv2 diffArena 6 8 0 ep1 rMut1.2 3 4
  let rMut2 := isDefEqProd diffEnv2 diffArena 6 8 0 ep1 r7.2 3 5
  let r8 := isDefEqProd diffEnvHidden diffArena 6 8 0 epVis rMut2.2 3 5
  let r9 := isDefEqProd diffEnv2 diffArena 6 8 0 epLctx rMut1.2 3 4
  let forgedPre : ToleanArtifact := {
    magicOk := true, headerKey := "PRE:lin", headerDigest := "H:p",
    payloadId := "p", reqQuot := true, reqClassical := false, decls := []
  }
  let r10 := toleanDecodeAndCheck (fun s => "H:" ++ s) "PRE:lin" true (fun _ => false) [] forgedPre
  [ ("V01_refl_id", r1.1.toRawCode),
    ("V02_delta_beta_eq", r2.1.toRawCode),
    ("V03_distinct_fvar_ne", r3.1.toRawCode),
    ("V04_depth_exhaust_no_poison", r4.1.toRawCode),
    ("V05_post_exhaust_eq", r5.1.toRawCode),
    ("V06_oob_same_id", r6.1.toRawCode),
    ("V07_env_epoch_inval", r7.1.toRawCode),
    ("V08_vis_limit_inval", r8.1.toRawCode),
    ("V09_lctx_epoch_inval", r9.1.toRawCode),
    ("V10_tolean_prelude_axiom_reject", if r10.1 then 1 else 0) ]

theorem thm_diff_verdicts_expected :
    defEqDiffVerdicts =
      [ ("V01_refl_id", 1),
        ("V02_delta_beta_eq", 1),
        ("V03_distinct_fvar_ne", 0),
        ("V04_depth_exhaust_no_poison", -1),
        ("V05_post_exhaust_eq", 1),
        ("V06_oob_same_id", -2),
        ("V07_env_epoch_inval", 0),
        ("V08_vis_limit_inval", 0),
        ("V09_lctx_epoch_inval", 0),
        ("V10_tolean_prelude_axiom_reject", 0) ] := by
  decide

#eval defEqDiffVerdicts

end DefEqFragmentSpec
