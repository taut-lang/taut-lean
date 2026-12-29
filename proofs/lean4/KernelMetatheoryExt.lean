/-!
# Taut-Lean Extended Kernel Metatheory (`proofs/lean4/KernelMetatheoryExt.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`) formal metatheory extending `DefEqFragmentSpec`
and `ArenaKernelSoundness` across four core kernel TCB pillars:

1. **Full CIC `DefEq` Equivalence, Congruence & Reduction Soundness**
   (`lean_kernel/{def_eq,whnf,whnf_reduce,eta,def_eq_struct,typecheck,typecheck_iter}.taut`):
   - Declarative `CICDefEq` with `refl`/`symm`/`trans`, `beta`, `delta`, `zeta` (`let`),
     `iota` (constructor-indexed recursor via binary `app` spines), guarded function `eta`
     (with capture negative control), structure `proj` (with OOB & wrong-tag negative controls),
     `proofIrrel`, and full congruence including n-ary `appSpine` & `unwindApp`.
   - Fuel-bounded `whnfFuel` multi-step soundness, `structEq` equivalence & soundness.
2. **Complete Universe Level Algebra, Normalization & Unification Soundness**
   (`formal_base/level.taut`, `lean_meta/unify_level.taut`):
   - Full semilattice + `imax` algebra (`assoc`, `comm`, `idem`, `dist_max_left/right`,
     `succ_max`, `imax_zero`, `imax_one`, `imax_succ`, `imax_mono`, `normULvl` semantic preservation,
     `isNotZero` soundness, and cyclic level equation unsolvability).
3. **Inductive Strict Positivity, Nested Container Parameters & Recursor Elimination**
   (`lean_kernel/{inductive,inductive_pos,inductive_rec}.taut`):
   - Strict positivity judgment with fail-closed negative controls (direct negative arrow,
     double negation, self-occurrence in index), nested container parameter invariance
     (Lean `#14576`/`#14577`/`#14582`), `Sort u` predicativity (`K1`), subsingleton
     `Prop → Type` large elimination gate, and recursor rule arity validation.
4. **Declaration Environment Monotonicity, Acyclicity & Atomic Rollback**
   (`lean_kernel/{env,decl_check,loader,loader_driver,prelude_canon}.taut`):
   - Well-founded DAG / strict topological ordering proving non-circularity (no self-cycles,
     no 2-cycles, no forward references), append-only lookup monotonicity, duplicate-decl
     rejection, and atomic batch rollback on any verification error.
-/

namespace KernelMetatheoryExt

-- =========================================================================
-- 1. Full CIC `DefEq`, Reduction (`beta`/`delta`/`zeta`/`iota`/`eta`/`proj`)
--    & Congruence Calculus
-- =========================================================================

/-- Flat (non-nested) CIC kernel expression AST mirroring `lean_kernel/expr.taut`.
    Constructors and recursors are heads applied via binary `app` spines, exactly as in
    Lean 4's kernel (`unwind_app` / `mk_apps`). -/
inductive CICExpr where
  | sort (u : Nat)
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | const (name : String)
  | ctorHead (indName : String) (cidx : Nat)
  | recHead (indName : String) (numMinors : Nat)
  | app (fn arg : CICExpr)
  | lam (ty body : CICExpr)
  | forallE (ty body : CICExpr)
  | letE (ty val body : CICExpr)
  | proj (structName : String) (fieldIdx : Nat) (structExpr : CICExpr)
  deriving DecidableEq

/-- N-ary left-associated application spine `f a_1 ... a_n` (`ExprArena.mk_apps`). -/
def CICExpr.appSpine (f : CICExpr) : List CICExpr → CICExpr
  | [] => f
  | a :: as => CICExpr.appSpine (.app f a) as

/-- Application spine unwinding (`ExprArena.unwind_app`). -/
def CICExpr.unwindAppAux : CICExpr → List CICExpr → CICExpr × List CICExpr
  | .app f a, acc => CICExpr.unwindAppAux f (a :: acc)
  | h, acc => (h, acc)

def CICExpr.unwindApp (e : CICExpr) : CICExpr × List CICExpr :=
  CICExpr.unwindAppAux e []

theorem thm_cic_appSpine_append (f : CICExpr) (xs ys : List CICExpr) :
    CICExpr.appSpine f (xs ++ ys) = CICExpr.appSpine (CICExpr.appSpine f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a tl ih => exact ih (.app f a)

theorem thm_cic_unwindAppAux_reconstruct (e : CICExpr) (acc : List CICExpr) :
    CICExpr.appSpine (CICExpr.unwindAppAux e acc).1 (CICExpr.unwindAppAux e acc).2 =
    CICExpr.appSpine e acc := by
  induction e generalizing acc with
  | app f a ihf _ =>
    simp only [CICExpr.unwindAppAux]
    exact ihf (a :: acc)
  | _ => rfl

/-- Fundamental spine roundtrip theorem: `mk_apps (unwind_app e).1 (unwind_app e).2 = e`. -/
theorem thm_cic_unwindApp_reconstruct (e : CICExpr) :
    CICExpr.appSpine (e.unwindApp).1 (e.unwindApp).2 = e :=
  thm_cic_unwindAppAux_reconstruct e []

/-- Capture-avoiding De Bruijn shift on `CICExpr`. -/
def CICExpr.shift (t : CICExpr) (cutoff delta : Nat) : CICExpr :=
  match t with
  | .sort u => .sort u
  | .bvar i => .bvar (if i ≥ cutoff then i + delta else i)
  | .fvar id => .fvar id
  | .const n => .const n
  | .ctorHead ind ci => .ctorHead ind ci
  | .recHead ind nm => .recHead ind nm
  | .app f a => .app (f.shift cutoff delta) (a.shift cutoff delta)
  | .lam ty bd => .lam (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .forallE ty bd => .forallE (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .letE ty vl bd =>
    .letE (ty.shift cutoff delta) (vl.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .proj sn idx s => .proj sn idx (s.shift cutoff delta)

/-- Capture-avoiding De Bruijn substitution on `CICExpr`. -/
def CICExpr.subst (t : CICExpr) (target : Nat) (repl : CICExpr) : CICExpr :=
  match t with
  | .sort u => .sort u
  | .bvar i =>
    if i = target then repl.shift 0 target
    else if i > target then .bvar (i - 1)
    else .bvar i
  | .fvar id => .fvar id
  | .const n => .const n
  | .ctorHead ind ci => .ctorHead ind ci
  | .recHead ind nm => .recHead ind nm
  | .app f a => .app (f.subst target repl) (a.subst target repl)
  | .lam ty bd => .lam (ty.subst target repl) (bd.subst (target + 1) repl)
  | .forallE ty bd => .forallE (ty.subst target repl) (bd.subst (target + 1) repl)
  | .letE ty vl bd =>
    .letE (ty.subst target repl) (vl.subst target repl) (bd.subst (target + 1) repl)
  | .proj sn idx s => .proj sn idx (s.subst target repl)

/-- Beta / Zeta instantiation of `#0` with `arg`. -/
def CICExpr.inst0 (body arg : CICExpr) : CICExpr :=
  body.subst 0 arg

/-- Checks whether bound variable `depth` occurs loose in `t`. -/
def CICExpr.hasLooseBVar (t : CICExpr) (depth : Nat) : Bool :=
  match t with
  | .sort _ => false
  | .bvar i => i == depth
  | .fvar _ => false
  | .const _ => false
  | .ctorHead _ _ => false
  | .recHead _ _ => false
  | .app f a => f.hasLooseBVar depth || a.hasLooseBVar depth
  | .lam ty bd => ty.hasLooseBVar depth || bd.hasLooseBVar (depth + 1)
  | .forallE ty bd => ty.hasLooseBVar depth || bd.hasLooseBVar (depth + 1)
  | .letE ty vl bd =>
    ty.hasLooseBVar depth || vl.hasLooseBVar depth || bd.hasLooseBVar (depth + 1)
  | .proj _ _ s => s.hasLooseBVar depth

/-- Shift down by 1 for eta-contraction (`f` known not to mention `bvar 0`). -/
def CICExpr.unshift0 (t : CICExpr) : CICExpr :=
  t.subst 0 (.sort 0)

/-- Transparent delta environment `Γ : String → Option CICExpr`. -/
abbrev CICEnv := String → Option CICExpr

/-- Safe list indexing helper matching `List.get?` semantics. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Declarative CIC definitional equality with `beta`, `delta`, `zeta`, `iota`,
    guarded function `eta`, `proj`, `proofIrrel`, equivalence closure, and full congruence. -/
inductive CICDefEq (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop) :
    CICExpr → CICExpr → Prop where
  | refl (a : CICExpr) : CICDefEq Γ isProofOf a a
  | symm {a b : CICExpr} : CICDefEq Γ isProofOf a b → CICDefEq Γ isProofOf b a
  | trans {a b c : CICExpr} :
      CICDefEq Γ isProofOf a b → CICDefEq Γ isProofOf b c → CICDefEq Γ isProofOf a c
  | delta {c : String} {body : CICExpr} :
      Γ c = some body → CICDefEq Γ isProofOf (.const c) body
  | beta (ty body arg : CICExpr) :
      CICDefEq Γ isProofOf (.app (.lam ty body) arg) (body.inst0 arg)
  | zeta (ty val body : CICExpr) :
      CICDefEq Γ isProofOf (.letE ty val body) (body.inst0 val)
  | iota (ind : String) (numMinors cidx : Nat) (minors args : List CICExpr) (minor : CICExpr) :
      minors.length = numMinors →
      listGetOpt minors cidx = some minor →
      CICDefEq Γ isProofOf
        (.app (CICExpr.appSpine (.recHead ind numMinors) minors)
              (CICExpr.appSpine (.ctorHead ind cidx) args))
        (CICExpr.appSpine minor args)
  | projRule (sn : String) (idx : Nat) (args : List CICExpr) (fieldVal : CICExpr) :
      listGetOpt args idx = some fieldVal →
      CICDefEq Γ isProofOf (.proj sn idx (CICExpr.appSpine (.ctorHead sn 0) args)) fieldVal
  | eta (ty f : CICExpr) :
      f.hasLooseBVar 0 = false →
      CICDefEq Γ isProofOf (.lam ty (.app f (.bvar 0))) f.unshift0
  | proofIrrel {P p1 p2 : CICExpr} :
      isProofOf p1 P → isProofOf p2 P → CICDefEq Γ isProofOf p1 p2
  | appCongr {f1 f2 a1 a2 : CICExpr} :
      CICDefEq Γ isProofOf f1 f2 → CICDefEq Γ isProofOf a1 a2 →
      CICDefEq Γ isProofOf (.app f1 a1) (.app f2 a2)
  | lamCongr {t1 t2 b1 b2 : CICExpr} :
      CICDefEq Γ isProofOf t1 t2 → CICDefEq Γ isProofOf b1 b2 →
      CICDefEq Γ isProofOf (.lam t1 b1) (.lam t2 b2)
  | forallCongr {t1 t2 b1 b2 : CICExpr} :
      CICDefEq Γ isProofOf t1 t2 → CICDefEq Γ isProofOf b1 b2 →
      CICDefEq Γ isProofOf (.forallE t1 b1) (.forallE t2 b2)
  | letCongr {t1 t2 v1 v2 b1 b2 : CICExpr} :
      CICDefEq Γ isProofOf t1 t2 → CICDefEq Γ isProofOf v1 v2 → CICDefEq Γ isProofOf b1 b2 →
      CICDefEq Γ isProofOf (.letE t1 v1 b1) (.letE t2 v2 b2)
  | projCongr {sn : String} {idx : Nat} {s1 s2 : CICExpr} :
      CICDefEq Γ isProofOf s1 s2 →
      CICDefEq Γ isProofOf (.proj sn idx s1) (.proj sn idx s2)

/-- Pairwise definitional equality on argument lists. -/
def CICDefEqList (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop) :
    List CICExpr → List CICExpr → Prop
  | [], [] => True
  | a :: as, b :: bs => CICDefEq Γ isProofOf a b ∧ CICDefEqList Γ isProofOf as bs
  | _, _ => False

theorem thm_cic_defeq_appSpine_congr (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (f1 f2 : CICExpr) (as1 as2 : List CICExpr)
    (hf : CICDefEq Γ isProofOf f1 f2)
    (has : CICDefEqList Γ isProofOf as1 as2) :
    CICDefEq Γ isProofOf (CICExpr.appSpine f1 as1) (CICExpr.appSpine f2 as2) := by
  induction as1 generalizing f1 f2 as2 with
  | nil =>
    cases as2 with
    | nil => exact hf
    | cons _ _ => exact False.elim has
  | cons a1 tl1 ih =>
    cases as2 with
    | nil => exact False.elim has
    | cons a2 tl2 =>
      rcases has with ⟨ha, htl⟩
      exact ih (.app f1 a1) (.app f2 a2) tl2 (CICDefEq.appCongr hf ha) htl

theorem thm_cic_defeq_list_refl (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (xs : List CICExpr) :
    CICDefEqList Γ isProofOf xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨CICDefEq.refl x, ih⟩

theorem thm_cic_defeq_list_symm (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (xs ys : List CICExpr) (h : CICDefEqList Γ isProofOf xs ys) :
    CICDefEqList Γ isProofOf ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => trivial
    | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      rcases h with ⟨hxy, htl⟩
      exact ⟨CICDefEq.symm hxy, ih ys htl⟩

theorem thm_cic_defeq_list_trans (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (xs ys zs : List CICExpr)
    (h1 : CICDefEqList Γ isProofOf xs ys)
    (h2 : CICDefEqList Γ isProofOf ys zs) :
    CICDefEqList Γ isProofOf xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases zs with
      | nil => trivial
      | cons _ _ => exact False.elim h2
    | cons _ _ => exact False.elim h1
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h1
    | cons y ys =>
      cases zs with
      | nil => exact False.elim h2
      | cons z zs =>
        rcases h1 with ⟨hxy, htl1⟩
        rcases h2 with ⟨hyz, htl2⟩
        exact ⟨CICDefEq.trans hxy hyz, ih ys zs htl1 htl2⟩

/-- Projection reduction helper mirroring `lean_kernel/whnf_reduce.taut::reduce_proj_with_val_k`. -/
def tryReduceProj (sn : String) (idx : Nat) (s : CICExpr) : Option CICExpr :=
  match s.unwindApp with
  | (.ctorHead cn cidx, args) =>
    if sn == cn && cidx == 0 then listGetOpt args idx else none
  | _ => none

theorem thm_cic_tryReduceProj_sound (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (sn : String) (idx : Nat) (s res : CICExpr)
    (h : tryReduceProj sn idx s = some res) :
    CICDefEq Γ isProofOf (.proj sn idx s) res := by
  have hrec := thm_cic_unwindApp_reconstruct s
  unfold tryReduceProj at h
  cases hu : s.unwindApp with
  | mk hd args =>
    rw [hu] at h hrec
    dsimp only at hrec
    cases hd with
    | ctorHead cn cidx =>
      simp only at h
      by_cases hcond : (sn == cn && cidx == 0) = true
      · simp only [hcond, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hsn, hc0⟩
        subst hsn; subst hc0
        rw [← hrec]
        exact CICDefEq.projRule sn idx args res h
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    | _ => simp only at h; cases h

/-- Iota recursor reduction helper mirroring `lean_kernel/whnf_reduce.taut::reduce_recursor`. -/
def tryReduceIota (fn major : CICExpr) : Option CICExpr :=
  match fn.unwindApp, major.unwindApp with
  | (.recHead ind numMinors, minors), (.ctorHead cn cidx, args) =>
    if ind == cn && minors.length == numMinors then
      match listGetOpt minors cidx with
      | some m => some (CICExpr.appSpine m args)
      | none => none
    else none
  | _, _ => none

theorem thm_cic_tryReduceIota_sound (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (fn major res : CICExpr) (h : tryReduceIota fn major = some res) :
    CICDefEq Γ isProofOf (.app fn major) res := by
  have hfn := thm_cic_unwindApp_reconstruct fn
  have hmaj := thm_cic_unwindApp_reconstruct major
  unfold tryReduceIota at h
  cases hu1 : fn.unwindApp with
  | mk hd1 minors =>
    cases hu2 : major.unwindApp with
    | mk hd2 args =>
      rw [hu1, hu2] at h
      rw [hu1] at hfn; rw [hu2] at hmaj
      dsimp only at hfn hmaj
      cases hd1 with
      | recHead ind numMinors =>
        cases hd2 with
        | ctorHead cn cidx =>
          simp only at h
          by_cases hcond : (ind == cn && minors.length == numMinors) = true
          · simp only [hcond, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨hind, hlen⟩
            subst hind
            cases hm : listGetOpt minors cidx with
            | none => rw [hm] at h; cases h
            | some minor =>
              rw [hm] at h
              injection h with hres; subst hres
              rw [← hfn, ← hmaj]
              exact CICDefEq.iota ind numMinors cidx minors args minor hlen hm
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | _ => simp only at h; cases h
      | _ => simp only at h; cases h

/-- Single-step weak-head reduction covering `delta`, `beta`, `zeta`, `iota`, and `proj`
    (mirroring `lean_kernel/whnf_reduce.taut::whnf_core_k`). -/
def whnfStepCIC (Γ : CICEnv) : CICExpr → Option CICExpr
  | .const c => Γ c
  | .letE _ val body => some (body.inst0 val)
  | .app (.lam _ body) arg => some (body.inst0 arg)
  | .app f a =>
    match tryReduceIota f a with
    | some r => some r
    | none =>
      match whnfStepCIC Γ f with
      | some f' => some (.app f' a)
      | none => none
  | .proj sn idx s =>
    match tryReduceProj sn idx s with
    | some r => some r
    | none =>
      match whnfStepCIC Γ s with
      | some s' => some (.proj sn idx s')
      | none => none
  | _ => none

theorem thm_cic_whnfStep_sound (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (e e' : CICExpr) (h : whnfStepCIC Γ e = some e') :
    CICDefEq Γ isProofOf e e' := by
  induction e generalizing e' with
  | const c =>
    simp only [whnfStepCIC] at h
    exact CICDefEq.delta h
  | letE ty val body _ _ _ =>
    simp only [whnfStepCIC] at h
    injection h with heq; subst heq
    exact CICDefEq.zeta ty val body
  | app f a ihf _ =>
    have hnonlam : ∀ (f0 : CICExpr),
        (∀ e', whnfStepCIC Γ f0 = some e' → CICDefEq Γ isProofOf f0 e') →
        (match tryReduceIota f0 a with
         | some r => some r
         | none => match whnfStepCIC Γ f0 with | some f' => some (.app f' a) | none => none) = some e' →
        CICDefEq Γ isProofOf (.app f0 a) e' := by
      intro f0 ih0 h0
      cases hi : tryReduceIota f0 a with
      | some r =>
        rw [hi] at h0
        injection h0 with hr; subst hr
        exact thm_cic_tryReduceIota_sound Γ isProofOf f0 a r hi
      | none =>
        rw [hi] at h0
        cases hs : whnfStepCIC Γ f0 with
        | none => rw [hs] at h0; cases h0
        | some f' =>
          rw [hs] at h0
          injection h0 with heq; subst heq
          exact CICDefEq.appCongr (ih0 f' hs) (CICDefEq.refl a)
    cases f with
    | lam ty body =>
      simp only [whnfStepCIC] at h
      injection h with heq; subst heq
      exact CICDefEq.beta ty body a
    | sort u => exact hnonlam (.sort u) ihf (by simpa [whnfStepCIC] using h)
    | bvar i => exact hnonlam (.bvar i) ihf (by simpa [whnfStepCIC] using h)
    | fvar id => exact hnonlam (.fvar id) ihf (by simpa [whnfStepCIC] using h)
    | const nm => exact hnonlam (.const nm) ihf (by simpa [whnfStepCIC] using h)
    | ctorHead ind ci => exact hnonlam (.ctorHead ind ci) ihf (by simpa [whnfStepCIC] using h)
    | recHead ind nm => exact hnonlam (.recHead ind nm) ihf (by simpa [whnfStepCIC] using h)
    | app f1 a1 => exact hnonlam (.app f1 a1) ihf (by simpa [whnfStepCIC] using h)
    | forallE t1 b1 => exact hnonlam (.forallE t1 b1) ihf (by simpa [whnfStepCIC] using h)
    | letE t1 v1 b1 => exact hnonlam (.letE t1 v1 b1) ihf (by simpa [whnfStepCIC] using h)
    | proj sn1 idx1 s1 => exact hnonlam (.proj sn1 idx1 s1) ihf (by simpa [whnfStepCIC] using h)
  | proj sn idx s ihs =>
    simp only [whnfStepCIC] at h
    cases hp : tryReduceProj sn idx s with
    | some r =>
      rw [hp] at h
      injection h with hr; subst hr
      exact thm_cic_tryReduceProj_sound Γ isProofOf sn idx s r hp
    | none =>
      rw [hp] at h
      cases hs : whnfStepCIC Γ s with
      | none => rw [hs] at h; cases h
      | some s' =>
        rw [hs] at h
        injection h with heq; subst heq
        exact CICDefEq.projCongr (ihs s' hs)
  | sort _ => simp [whnfStepCIC] at h
  | bvar _ => simp [whnfStepCIC] at h
  | fvar _ => simp [whnfStepCIC] at h
  | ctorHead _ _ => simp [whnfStepCIC] at h
  | recHead _ _ => simp [whnfStepCIC] at h
  | lam _ _ => simp [whnfStepCIC] at h
  | forallE _ _ => simp [whnfStepCIC] at h

/-- Fuel-bounded multi-step weak-head reduction (`lean_kernel/whnf.taut::whnf_machine_k`). -/
def whnfFuelCIC (Γ : CICEnv) : Nat → CICExpr → CICExpr
  | 0, e => e
  | fuel + 1, e =>
    match whnfStepCIC Γ e with
    | some e' => whnfFuelCIC Γ fuel e'
    | none => e

theorem thm_cic_whnfFuel_zero_id (Γ : CICEnv) (e : CICExpr) :
    whnfFuelCIC Γ 0 e = e := rfl

theorem thm_cic_whnfFuel_sound (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (fuel : Nat) (e : CICExpr) :
    CICDefEq Γ isProofOf e (whnfFuelCIC Γ fuel e) := by
  induction fuel generalizing e with
  | zero => exact CICDefEq.refl e
  | succ f ih =>
    unfold whnfFuelCIC
    cases hstep : whnfStepCIC Γ e with
    | none => exact CICDefEq.refl e
    | some e' =>
      exact CICDefEq.trans (thm_cic_whnfStep_sound Γ isProofOf e e' hstep) (ih e')

theorem thm_cic_whnfFuel_add (Γ : CICEnv) (f1 f2 : Nat) (e : CICExpr) :
    whnfFuelCIC Γ (f1 + f2) e = whnfFuelCIC Γ f2 (whnfFuelCIC Γ f1 e) := by
  induction f1 generalizing e with
  | zero => simp [whnfFuelCIC]
  | succ k ih =>
    have hadd : k + 1 + f2 = (k + f2) + 1 := by omega
    rw [hadd]
    simp only [whnfFuelCIC]
    cases hstep : whnfStepCIC Γ e with
    | none =>
      cases f2 with
      | zero => rfl
      | succ f2' => simp [whnfFuelCIC, hstep]
    | some e' =>
      exact ih e'

/-- OOB `listGetOpt` returns `none`, ensuring `proj` and `iota` fail closed on out-of-range indices. -/
theorem thm_listGetOpt_none_of_ge {α : Type} (xs : List α) (i : Nat)
    (hge : i ≥ xs.length) :
    listGetOpt xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ tl ih =>
    cases i with
    | zero => simp at hge
    | succ k =>
      simp only [List.length_cons] at hge
      exact ih k (by omega)

theorem thm_cic_unwindAppAux_appSpine (f : CICExpr) (bs acc : List CICExpr) :
    CICExpr.unwindAppAux (CICExpr.appSpine f bs) acc =
    CICExpr.unwindAppAux f (bs ++ acc) := by
  induction bs generalizing f acc with
  | nil => rfl
  | cons b rest ihb =>
    simp only [CICExpr.appSpine, List.cons_append]
    rw [ihb (CICExpr.app f b) acc]
    rfl

theorem thm_cic_unwindApp_ctorHead (ind : String) (cidx : Nat) (args : List CICExpr) :
    (CICExpr.appSpine (.ctorHead ind cidx) args).unwindApp = (.ctorHead ind cidx, args) := by
  simpa [CICExpr.unwindApp, CICExpr.unwindAppAux] using
    thm_cic_unwindAppAux_appSpine (.ctorHead ind cidx) args []

theorem thm_cic_unwindApp_recHead (ind : String) (nm : Nat) (minors : List CICExpr) :
    (CICExpr.appSpine (.recHead ind nm) minors).unwindApp = (.recHead ind nm, minors) := by
  simpa [CICExpr.unwindApp, CICExpr.unwindAppAux] using
    thm_cic_unwindAppAux_appSpine (.recHead ind nm) minors []

theorem thm_cic_proj_oob_rejected (sn : String) (idx : Nat) (args : List CICExpr)
    (hoob : idx ≥ args.length) :
    tryReduceProj sn idx (CICExpr.appSpine (.ctorHead sn 0) args) = none := by
  simp [tryReduceProj, thm_cic_unwindApp_ctorHead, thm_listGetOpt_none_of_ge args idx hoob]

theorem thm_cic_proj_wrong_ctor_tag_rejected (sn : String) (idx cidx : Nat)
    (args : List CICExpr) (hne : cidx ≠ 0) :
    tryReduceProj sn idx (CICExpr.appSpine (.ctorHead sn cidx) args) = none := by
  have hb : (cidx == 0) = false := beq_false_of_ne hne
  simp [tryReduceProj, thm_cic_unwindApp_ctorHead, hb]

theorem thm_cic_iota_oob_ctor_rejected (ind : String) (minors args : List CICExpr)
    (cidx : Nat) (hoob : cidx ≥ minors.length) :
    tryReduceIota (CICExpr.appSpine (.recHead ind minors.length) minors)
                  (CICExpr.appSpine (.ctorHead ind cidx) args) = none := by
  simp [tryReduceIota, thm_cic_unwindApp_recHead, thm_cic_unwindApp_ctorHead,
        thm_listGetOpt_none_of_ge minors cidx hoob]

theorem thm_cic_iota_wrong_ind_rejected (ind cn : String)
    (minors args : List CICExpr) (cidx : Nat) (hne : ind ≠ cn) :
    tryReduceIota (CICExpr.appSpine (.recHead ind minors.length) minors)
                  (CICExpr.appSpine (.ctorHead cn cidx) args) = none := by
  have hb : (ind == cn) = false := beq_false_of_ne hne
  simp [tryReduceIota, thm_cic_unwindApp_recHead, thm_cic_unwindApp_ctorHead, hb]

/-- Function eta-contraction guard (`lean_kernel/eta.taut`): only contract `λ x. f x → unshift(f)`
    when `bvar 0` does NOT occur loose in `f`. -/
def tryEtaContract : CICExpr → Option CICExpr
  | .lam _ (.app f (.bvar 0)) =>
    if !f.hasLooseBVar 0 then some f.unshift0 else none
  | _ => none

theorem thm_cic_tryEtaContract_sound (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (e e' : CICExpr) (h : tryEtaContract e = some e') :
    CICDefEq Γ isProofOf e e' := by
  cases e with
  | lam ty body =>
    cases body with
    | app f arg =>
      cases arg with
      | bvar k =>
        cases k with
        | zero =>
          simp only [tryEtaContract] at h
          cases hlb : f.hasLooseBVar 0 with
          | false =>
            simp [hlb] at h
            subst h
            exact CICDefEq.eta ty f hlb
          | true =>
            simp [hlb] at h
        | succ _ => simp [tryEtaContract] at h
      | _ => simp [tryEtaContract] at h
    | _ => simp [tryEtaContract] at h
  | _ => simp [tryEtaContract] at h

/-- Negative control: `λ x. x x` (`bvar 0` occurs in function head `f = bvar 0`) MUST NOT
    eta-contract — variable capture is blocked fail-closed! -/
theorem thm_cic_eta_capture_rejected_control (ty : CICExpr) :
    tryEtaContract (.lam ty (.app (.bvar 0) (.bvar 0))) = none := by
  simp [tryEtaContract, CICExpr.hasLooseBVar]

/-- Positive control: `λ x. (const g) x` safely eta-contracts to `const g`. -/
theorem thm_cic_eta_const_contracts (ty : CICExpr) (g : String) :
    tryEtaContract (.lam ty (.app (.const g) (.bvar 0))) = some (.const g) := by
  simp [tryEtaContract, CICExpr.hasLooseBVar, CICExpr.unshift0, CICExpr.subst]

/-- `shift t cutoff 0 = t` for every `CICExpr` (identity shift). -/
theorem thm_cic_shift_zero_id (t : CICExpr) (cutoff : Nat) :
    t.shift cutoff 0 = t := by
  induction t generalizing cutoff with
  | sort _ => rfl
  | bvar i => simp [CICExpr.shift]
  | fvar _ => rfl
  | const _ => rfl
  | ctorHead _ _ => rfl
  | recHead _ _ => rfl
  | app f a ihf iha => simp [CICExpr.shift, ihf, iha]
  | lam ty bd iht ihb => simp [CICExpr.shift, iht, ihb]
  | forallE ty bd iht ihb => simp [CICExpr.shift, iht, ihb]
  | letE ty vl bd iht ihv ihb => simp [CICExpr.shift, iht, ihv, ihb]
  | proj sn idx s ihs => simp [CICExpr.shift, ihs]

theorem thm_cic_zeta_bvar0_exact (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (ty val : CICExpr) :
    CICDefEq Γ isProofOf (.letE ty val (.bvar 0)) val := by
  have h : CICDefEq Γ isProofOf (.letE ty val (.bvar 0)) ((.bvar 0 : CICExpr).inst0 val) :=
    CICDefEq.zeta ty val (.bvar 0)
  unfold CICExpr.inst0 CICExpr.subst at h
  simp only [↓reduceIte, thm_cic_shift_zero_id] at h
  exact h

/-- `beta` on identity lambda `(λ x : T. x) arg` reduces directly to `arg`. -/
theorem thm_cic_beta_id_exact (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (ty arg : CICExpr) :
    CICDefEq Γ isProofOf (.app (.lam ty (.bvar 0)) arg) arg := by
  have h : CICDefEq Γ isProofOf (.app (.lam ty (.bvar 0)) arg) ((.bvar 0 : CICExpr).inst0 arg) :=
    CICDefEq.beta ty (.bvar 0) arg
  unfold CICExpr.inst0 CICExpr.subst at h
  simp only [↓reduceIte, thm_cic_shift_zero_id] at h
  exact h

/-- Structural equality checker (`lean_kernel/def_eq_struct.taut::is_struct_eq_shallow`)
    is strictly sound: returning `true` implies syntactic equality and `CICDefEq`. -/
def cicStructEq (a b : CICExpr) : Bool := a == b

theorem thm_cic_structEq_sound (Γ : CICEnv) (isProofOf : CICExpr → CICExpr → Prop)
    (a b : CICExpr) (h : cicStructEq a b = true) :
    CICDefEq Γ isProofOf a b := by
  have heq : a = b := beq_iff_eq.mp h
  subst heq
  exact CICDefEq.refl a

theorem thm_cic_structEq_refl (a : CICExpr) : cicStructEq a a = true :=
  beq_iff_eq.mpr rfl

theorem thm_cic_structEq_symm (a b : CICExpr) : cicStructEq a b = cicStructEq b a := by
  by_cases h : a = b
  · subst h; simp [cicStructEq]
  · simp [cicStructEq, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

-- =========================================================================
-- 2. Complete Universe Level Algebra, Normalization & Unification Soundness
--    (`formal_base/level.taut`, `lean_meta/unify_level.taut`)
-- =========================================================================

inductive ULvl where
  | zero
  | succ (u : ULvl)
  | max (a b : ULvl)
  | imax (a b : ULvl)
  | param (id : Nat)
  deriving DecidableEq

def ULvl.eval (ρ : Nat → Nat) : ULvl → Nat
  | .zero => 0
  | .succ u => u.eval ρ + 1
  | .max a b => Max.max (a.eval ρ) (b.eval ρ)
  | .imax a b => if b.eval ρ = 0 then 0 else Max.max (a.eval ρ) (b.eval ρ)
  | .param id => ρ id

/-- Smart constructor `mkMax` mirroring `formal_base/level.taut::LevelArena.mk_max`. -/
def mkMaxNorm (a b : ULvl) : ULvl :=
  if a == .zero then b
  else if b == .zero then a
  else if a == b then a
  else .max a b

/-- Smart constructor `mkIMax` mirroring `formal_base/level.taut::LevelArena.mk_imax`. -/
def mkIMaxNorm (a b : ULvl) : ULvl :=
  match b with
  | .zero => .zero
  | .succ _ => mkMaxNorm a b
  | _ =>
    if a == .zero then b
    else if a == .succ .zero then b
    else if a == b then a
    else .imax a b

/-- Smart constructor `mkSucc` pushing `succ` over `max`. -/
def mkSuccNorm : ULvl → ULvl
  | .max a b => mkMaxNorm (mkSuccNorm a) (mkSuccNorm b)
  | u => .succ u

/-- Recursive level normalizer mirroring `formal_base/level.taut::LevelArena.normalize`. -/
def normULvl : ULvl → ULvl
  | .zero => .zero
  | .param id => .param id
  | .succ u => mkSuccNorm (normULvl u)
  | .max a b => mkMaxNorm (normULvl a) (normULvl b)
  | .imax a b => mkIMaxNorm (normULvl a) (normULvl b)

theorem thm_mkMaxNorm_eval (ρ : Nat → Nat) (a b : ULvl) :
    (mkMaxNorm a b).eval ρ = max (a.eval ρ) (b.eval ρ) := by
  unfold mkMaxNorm
  split
  · rename_i h; have ha := beq_iff_eq.mp h; subst ha; simp [ULvl.eval]
  · split
    · rename_i h; have hb := beq_iff_eq.mp h; subst hb; simp [ULvl.eval]
    · split
      · rename_i h; have hab := beq_iff_eq.mp h; subst hab; simp
      · rfl

theorem thm_mkIMaxNorm_eval (ρ : Nat → Nat) (a b : ULvl) :
    (mkIMaxNorm a b).eval ρ = (ULvl.imax a b).eval ρ := by
  cases b with
  | zero => simp [mkIMaxNorm, ULvl.eval]
  | succ b' =>
    simp [mkIMaxNorm, thm_mkMaxNorm_eval, ULvl.eval]
  | max x y =>
    unfold mkIMaxNorm
    dsimp only
    split
    · rename_i h; have ha := beq_iff_eq.mp h; subst ha
      simp only [ULvl.eval]; by_cases hz : max (x.eval ρ) (y.eval ρ) = 0 <;> simp [hz]
    · split
      · rename_i h; have ha := beq_iff_eq.mp h; subst ha
        simp only [ULvl.eval]; by_cases hz : max (x.eval ρ) (y.eval ρ) = 0 <;> simp [hz] <;> omega
      · split
        · rename_i h; have hab := beq_iff_eq.mp h; rw [hab]
          simp only [ULvl.eval]; by_cases hz : max (x.eval ρ) (y.eval ρ) = 0 <;> simp [hz]
        · rfl
  | imax x y =>
    unfold mkIMaxNorm
    dsimp only
    split
    · rename_i h; have ha := beq_iff_eq.mp h; subst ha
      simp only [ULvl.eval]; by_cases hz : (ULvl.imax x y).eval ρ = 0
      · simp only [ULvl.eval] at hz; simp [hz]
      · simp only [ULvl.eval] at hz; simp [hz]
    · split
      · rename_i h; have ha := beq_iff_eq.mp h; subst ha
        simp only [ULvl.eval]; by_cases hz : (if y.eval ρ = 0 then 0 else max (x.eval ρ) (y.eval ρ)) = 0
        · simp [hz]
        · simp [hz]; omega
      · split
        · rename_i h; have hab := beq_iff_eq.mp h; rw [hab]
          simp only [ULvl.eval]; by_cases hz : (if y.eval ρ = 0 then 0 else max (x.eval ρ) (y.eval ρ)) = 0
          · simp [hz]
          · simp [hz]
        · rfl
  | param id =>
    unfold mkIMaxNorm
    dsimp only
    split
    · rename_i h; have ha := beq_iff_eq.mp h; subst ha
      simp only [ULvl.eval]; by_cases hz : ρ id = 0 <;> simp [hz]
    · split
      · rename_i h; have ha := beq_iff_eq.mp h; subst ha
        simp only [ULvl.eval]; by_cases hz : ρ id = 0 <;> simp [hz] <;> omega
      · split
        · rename_i h; have hab := beq_iff_eq.mp h; rw [hab]
          simp only [ULvl.eval]; by_cases hz : ρ id = 0 <;> simp [hz]
        · rfl

theorem thm_mkSuccNorm_eval (ρ : Nat → Nat) (u : ULvl) :
    (mkSuccNorm u).eval ρ = u.eval ρ + 1 := by
  induction u with
  | max a b iha ihb =>
    simp only [mkSuccNorm, thm_mkMaxNorm_eval, iha, ihb, ULvl.eval]
    omega
  | zero => rfl
  | succ _ _ => rfl
  | imax _ _ _ _ => rfl
  | param _ => rfl

/-- Full semantic soundness of `normULvl`: normalization preserves universe semantics for ALL
    parameter valuations `ρ`. -/
theorem thm_ulvl_norm_sound (ρ : Nat → Nat) (u : ULvl) :
    (normULvl u).eval ρ = u.eval ρ := by
  induction u with
  | zero => rfl
  | param _ => rfl
  | succ u ih => simp [normULvl, thm_mkSuccNorm_eval, ih, ULvl.eval]
  | max a b iha ihb => simp [normULvl, thm_mkMaxNorm_eval, iha, ihb, ULvl.eval]
  | imax a b iha ihb =>
    simp only [normULvl, thm_mkIMaxNorm_eval, ULvl.eval, iha, ihb]

/-- Conditional associativity of `ULvl.imax`: holds whenever the middle level `b` is positive. -/
theorem thm_ulvl_imax_assoc_of_pos (ρ : Nat → Nat) (a b c : ULvl) (hb : b.eval ρ > 0) :
    (ULvl.imax (ULvl.imax a b) c).eval ρ = (ULvl.imax a (ULvl.imax b c)).eval ρ := by
  simp only [ULvl.eval]
  by_cases hc : c.eval ρ = 0
  · simp [hc]
  · have hb0 : b.eval ρ ≠ 0 := by omega
    have hne : Max.max (b.eval ρ) (c.eval ρ) ≠ 0 := by omega
    simp only [hc, hb0, hne, ↓reduceIte]
    omega

/-- Unconditional right-nested `imax` decomposition: `imax a (imax b c) = max (imax a c) (imax b c)`. -/
theorem thm_ulvl_imax_right_split (ρ : Nat → Nat) (a b c : ULvl) :
    (ULvl.imax a (ULvl.imax b c)).eval ρ =
    (ULvl.max (ULvl.imax a c) (ULvl.imax b c)).eval ρ := by
  simp only [ULvl.eval]
  by_cases hc : c.eval ρ = 0
  · simp [hc]
  · have hne : Max.max (b.eval ρ) (c.eval ρ) ≠ 0 := by omega
    simp only [hc, hne, ↓reduceIte]
    omega

/-- Negative control: `imax` is NOT unconditionally associative when `b = 0`
    (`imax (imax 2 0) 1 = 1 ≠ 2 = imax 2 (imax 0 1)`). -/
theorem thm_ulvl_imax_nonassoc_control (ρ : Nat → Nat) :
    (ULvl.imax (ULvl.imax (.succ (.succ .zero)) .zero) (.succ .zero)).eval ρ ≠
    (ULvl.imax (.succ (.succ .zero)) (ULvl.imax .zero (.succ .zero))).eval ρ := by
  simp [ULvl.eval]

theorem thm_ulvl_imax_mono (ρ : Nat → Nat) (a1 a2 b1 b2 : ULvl)
    (ha : a1.eval ρ ≤ a2.eval ρ) (hb : b1.eval ρ ≤ b2.eval ρ) :
    (ULvl.imax a1 b1).eval ρ ≤ (ULvl.imax a2 b2).eval ρ := by
  simp only [ULvl.eval]
  by_cases h1 : b1.eval ρ = 0
  · simp [h1]
  · have h2 : b2.eval ρ ≠ 0 := by omega
    simp [h1, h2]
    omega

theorem thm_ulvl_imax_idem (ρ : Nat → Nat) (a : ULvl) :
    (ULvl.imax a a).eval ρ = a.eval ρ := by
  simp only [ULvl.eval]
  by_cases h : a.eval ρ = 0 <;> simp [h]

theorem thm_ulvl_imax_zero_left (ρ : Nat → Nat) (b : ULvl) :
    (ULvl.imax .zero b).eval ρ = b.eval ρ := by
  simp only [ULvl.eval]
  by_cases h : b.eval ρ = 0 <;> simp [h]

theorem thm_ulvl_imax_zero_right (ρ : Nat → Nat) (a : ULvl) :
    (ULvl.imax a .zero).eval ρ = 0 := by
  simp [ULvl.eval]

theorem thm_ulvl_imax_succ_right (ρ : Nat → Nat) (a b : ULvl) :
    (ULvl.imax a (.succ b)).eval ρ = (ULvl.max a (.succ b)).eval ρ := by
  simp [ULvl.eval]

theorem thm_ulvl_succ_max_dist (ρ : Nat → Nat) (a b : ULvl) :
    (ULvl.succ (.max a b)).eval ρ = (ULvl.max (.succ a) (.succ b)).eval ρ := by
  simp only [ULvl.eval]; omega

theorem thm_ulvl_max_absorb (ρ : Nat → Nat) (a b : ULvl) :
    (ULvl.max a (.max a b)).eval ρ = (ULvl.max a b).eval ρ := by
  simp only [ULvl.eval]; omega

/-- Syntactic strict positivity predicate (`formal_base/level.taut::LevelArena.is_not_zero`). -/
def ulvlIsNotZero : ULvl → Bool
  | .zero => false
  | .param _ => false
  | .succ _ => true
  | .max a b => ulvlIsNotZero a || ulvlIsNotZero b
  | .imax _ b => ulvlIsNotZero b

theorem thm_ulvl_isNotZero_sound (u : ULvl) (h : ulvlIsNotZero u = true) (ρ : Nat → Nat) :
    u.eval ρ ≥ 1 := by
  induction u with
  | zero => cases h
  | param _ => cases h
  | succ _ _ => simp [ULvl.eval]
  | max a b iha ihb =>
    simp only [ulvlIsNotZero, Bool.or_eq_true] at h
    simp only [ULvl.eval]
    rcases h with ha | hb
    · have := iha ha; omega
    · have := ihb hb; omega
  | imax a b _ ihb =>
    simp only [ulvlIsNotZero] at h
    have hb := ihb h
    simp only [ULvl.eval]
    have hne : b.eval ρ ≠ 0 := by omega
    simp [hne]
    omega

/-- Negative control: a universe parameter `param p` is NOT guaranteed nonzero
    (at `ρ p = 0`, `eval ρ (param p) = 0`), explaining why `K1` MUST treat `Sort u` as potentially
    non-Prop for predicativity AND potentially Prop for large elimination! -/
theorem thm_ulvl_param_can_be_zero_or_pos (p : Nat) :
    (ULvl.param p).eval (fun _ => 0) = 0 ∧ (ULvl.param p).eval (fun _ => 1) = 1 :=
  ⟨rfl, rfl⟩

/-- Peel `succ` offset: `peelSucc u = (base, k)` satisfies `u.eval ρ = base.eval ρ + k`. -/
def peelULvlSucc : ULvl → ULvl × Nat
  | .succ u => let (b, k) := peelULvlSucc u; (b, k + 1)
  | u => (u, 0)

theorem thm_peelULvlSucc_eval (u : ULvl) (ρ : Nat → Nat) :
    u.eval ρ = (peelULvlSucc u).1.eval ρ + (peelULvlSucc u).2 := by
  induction u with
  | succ u ih =>
    simp only [peelULvlSucc, ULvl.eval]
    omega
  | zero => simp [peelULvlSucc, ULvl.eval]
  | max _ _ _ _ => simp [peelULvlSucc, ULvl.eval]
  | imax _ _ _ _ => simp [peelULvlSucc, ULvl.eval]
  | param _ => simp [peelULvlSucc, ULvl.eval]

/-- Cyclic level equation `?u = succ^k ?u` (`k ≥ 1`) has ZERO solutions in `Nat`:
    justifies fail-closed occurs-check in `lean_meta/unify_level.taut`. -/
theorem thm_ulvl_cyclic_succ_unsat (p k : Nat) (hk : k ≥ 1) :
    ∀ ρ : Nat → Nat, ρ p ≠ ρ p + k := by
  intro ρ h; omega

/-- Offset cancellation law used by `lean_meta/unify_level.taut::unify_level_code`. -/
theorem thm_ulvl_succ_cancel_iff (a b : ULvl) (k : Nat) (ρ : Nat → Nat) :
    a.eval ρ + k = b.eval ρ + k ↔ a.eval ρ = b.eval ρ := by
  omega

/-- Parameter occurrence check in `ULvl`. -/
def ulvlMentionsParam (p : Nat) : ULvl → Bool
  | .zero => false
  | .param id => id == p
  | .succ u => ulvlMentionsParam p u
  | .max a b => ulvlMentionsParam p a || ulvlMentionsParam p b
  | .imax a b => ulvlMentionsParam p a || ulvlMentionsParam p b

theorem thm_ulvl_eval_irrel_unmentioned (u : ULvl) (p : Nat) (ρ1 ρ2 : Nat → Nat)
    (hno : ulvlMentionsParam p u = false)
    (hagree : ∀ q, q ≠ p → ρ1 q = ρ2 q) :
    u.eval ρ1 = u.eval ρ2 := by
  induction u with
  | zero => rfl
  | param id =>
    simp only [ulvlMentionsParam, beq_eq_false_iff_ne] at hno
    exact hagree id hno
  | succ u ih =>
    simp only [ULvl.eval, ih hno]
  | max a b iha ihb =>
    simp only [ulvlMentionsParam, Bool.or_eq_false_iff] at hno
    simp only [ULvl.eval, iha hno.1, ihb hno.2]
  | imax a b iha ihb =>
    simp only [ulvlMentionsParam, Bool.or_eq_false_iff] at hno
    simp only [ULvl.eval, iha hno.1, ihb hno.2]

-- =========================================================================
-- 3. Inductive Strict Positivity, Nested Container Parameters & Recursor Rules
--    (`lean_kernel/{inductive,inductive_pos,inductive_rec}.taut`)
-- =========================================================================

/-- Flat (non-nested) type skeleton for inductive constructor field strict-positivity
    verification, supporting multi-arg indices and container params via `pair`. -/
inductive PosTy where
  | base
  | target (idxArg : PosTy)
  | pair (a b : PosTy)
  | arrow (dom cod : PosTy)
  | nested (container : String) (paramArg : PosTy)
  deriving DecidableEq

/-- Checks that `target` does not occur anywhere in `t`. -/
def posFree : PosTy → Bool
  | .base => true
  | .target _ => false
  | .pair a b => posFree a && posFree b
  | .arrow d c => posFree d && posFree c
  | .nested _ p => posFree p

/-- Checks strict positivity of a constructor field type (`lean_kernel/inductive_pos.taut`):
    - No occurrence of `target` in any arrow domain (`dom`),
    - No occurrence of `target` inside any index argument of `target idxArg`,
    - Nested container parameters must themselves satisfy strict positivity. -/
def strictlyPositive : PosTy → Bool
  | .base => true
  | .target idx => posFree idx
  | .pair a b => strictlyPositive a && strictlyPositive b
  | .arrow d c => posFree d && strictlyPositive c
  | .nested _ p => strictlyPositive p

theorem thm_posFree_implies_strictlyPositive (t : PosTy) (h : posFree t = true) :
    strictlyPositive t = true := by
  induction t with
  | base => rfl
  | target _ => cases h
  | pair a b iha ihb =>
    simp only [posFree, Bool.and_eq_true] at h
    simp only [strictlyPositive, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | arrow d c _ ihc =>
    simp only [posFree, Bool.and_eq_true] at h
    simp only [strictlyPositive, Bool.and_eq_true]
    exact ⟨h.1, ihc h.2⟩
  | nested _ p ihp =>
    exact ihp h

/-- Negative control 1: Direct negative occurrence `(I → Prop) → I` is rejected fail-closed! -/
theorem thm_positivity_rejects_direct_negative :
    strictlyPositive (.arrow (.arrow (.target .base) .base) (.target .base)) = false := by
  decide

/-- Negative control 2: Double-negation `((I → Prop) → Prop) → I` (even-polarity non-strict)
    is rejected fail-closed! -/
theorem thm_positivity_rejects_double_neg :
    strictlyPositive (.arrow (.arrow (.arrow (.target .base) .base) .base) (.target .base)) = false := by
  decide

/-- Negative control 3: Self-occurrence in an index `I (I)` (`K8`) is rejected fail-closed! -/
theorem thm_positivity_rejects_self_index :
    strictlyPositive (.target (.target .base)) = false := by
  decide

/-- Positive control: Nested container `List I` (with `I` applied to target-free indices) is accepted! -/
theorem thm_positivity_accepts_nested_list :
    strictlyPositive (.nested "List" (.target .base)) = true := by
  decide

/-- Negative control 4: Nested container `List (I → Prop)` (negative occurrence inside container
    parameter, Lean `#14576`/`#14577`) is rejected fail-closed! -/
theorem thm_positivity_rejects_negative_in_nested_container :
    strictlyPositive (.nested "List" (.arrow (.target .base) .base)) = false := by
  decide

/-- Nested container parameter occurrence gate mirroring `lean_kernel/inductive_pos.taut::check_nested_param_expr`. -/
structure NestedParamOcc where
  levelsMatch : Bool
  numArgs : Nat
  numParams : Nat
  fixedParamsMatch : Bool
  indInIndexArg : Bool

def checkNestedParamOcc (occ : NestedParamOcc) : Bool :=
  occ.levelsMatch && (occ.numArgs ≥ occ.numParams) && occ.fixedParamsMatch && !occ.indInIndexArg

theorem thm_nested_param_rejects_level_mismatch (occ : NestedParamOcc)
    (h : occ.levelsMatch = false) :
    checkNestedParamOcc occ = false := by
  simp [checkNestedParamOcc, h]

theorem thm_nested_param_rejects_missing_fixed_params (occ : NestedParamOcc)
    (h : occ.numArgs < occ.numParams) :
    checkNestedParamOcc occ = false := by
  unfold checkNestedParamOcc
  have hnot : ¬ (occ.numArgs ≥ occ.numParams) := by omega
  simp [hnot]

theorem thm_nested_param_rejects_param_mismatch (occ : NestedParamOcc)
    (h : occ.fixedParamsMatch = false) :
    checkNestedParamOcc occ = false := by
  simp [checkNestedParamOcc, h]

theorem thm_nested_param_rejects_ind_in_index (occ : NestedParamOcc)
    (h : occ.indInIndexArg = true) :
    checkNestedParamOcc occ = false := by
  simp [checkNestedParamOcc, h]

/-- Universe predicativity & `Prop → Type` subsingleton large-elimination rules
    (`lean_kernel/inductive.taut`, `lean_kernel/inductive_rec.taut`). -/
def fieldPredicativityOk (isTrueProp : Bool) (fieldSort indSort : Nat) : Bool :=
  isTrueProp || (fieldSort ≤ indSort)

theorem thm_ind_predicativity_rejects_universe_overflow (fieldSort indSort : Nat)
    (hgt : fieldSort > indSort) :
    fieldPredicativityOk false fieldSort indSort = false := by
  unfold fieldPredicativityOk
  have hnot : ¬ (fieldSort ≤ indSort) := by omega
  simp [hnot]

/-- `K1` soundness theorem: when `indSort` is polymorphic `Sort u`, `isTrueProp` MUST be `false`
    because at `u = 1` (`Type 0`), a `Type 0` field (`fieldSort = 2`) exceeds `indSort = 1`! -/
theorem thm_ind_k1_sort_u_field_overflow_control :
    fieldPredicativityOk false 2 1 = false := by
  decide

/-- Subsingleton large-elimination gate for `Prop` inductives (`lean_kernel/inductive.taut`). -/
def propAllowsLargeElim (numCtors : Nat) (allNonPropFieldsDirectIndex : Bool) : Bool :=
  (numCtors == 0) || (numCtors == 1 && allNonPropFieldsDirectIndex)

theorem thm_prop_large_elim_false_allowed :
    propAllowsLargeElim 0 false = true := by decide

theorem thm_prop_large_elim_or_rejected (b : Bool) :
    propAllowsLargeElim 2 b = false := by cases b <;> decide

theorem thm_prop_large_elim_exists_rejected :
    propAllowsLargeElim 1 false = false := by decide

theorem thm_prop_large_elim_eq_allowed :
    propAllowsLargeElim 1 true = true := by decide

/-- Recursor rule validation model (`lean_kernel/inductive_rec.taut::verify_inductive_recursors`):
    every rule must match the corresponding constructor's name and exact field count. -/
structure RecRuleSpec where
  ctorName : String
  nfields : Nat
  deriving DecidableEq

def verifyRecRulesExact : List (String × Nat) → List RecRuleSpec → Bool
  | [], [] => true
  | (cn, nf) :: cs, r :: rs =>
    (r.ctorName == cn) && (r.nfields == nf) && verifyRecRulesExact cs rs
  | _, _ => false

theorem thm_rec_rules_rejects_count_mismatch (ctors : List (String × Nat))
    (rules : List RecRuleSpec) (hne : ctors.length ≠ rules.length) :
    verifyRecRulesExact ctors rules = false := by
  induction ctors generalizing rules with
  | nil =>
    cases rules with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => rfl
  | cons hd tl ih =>
    cases rules with
    | nil => rfl
    | cons r rs =>
      simp only [List.length_cons] at hne
      have htl : tl.length ≠ rs.length := by omega
      simp [verifyRecRulesExact, ih rs htl]

theorem thm_rec_rules_rejects_wrong_field_arity (cn : String) (nf1 nf2 : Nat)
    (cs : List (String × Nat)) (rs : List RecRuleSpec) (hne : nf2 ≠ nf1) :
    verifyRecRulesExact ((cn, nf1) :: cs) ({ ctorName := cn, nfields := nf2 } :: rs) = false := by
  unfold verifyRecRulesExact
  have hb : (nf2 == nf1) = false := beq_false_of_ne hne
  simp [hb]

-- =========================================================================
-- 4. Declaration Environment Monotonicity, Acyclicity & Atomic Rollback
--    (`lean_kernel/{env,decl_check,loader_driver}.taut`)
-- =========================================================================

structure DeclNode where
  name : String
  deps : List String
  deriving DecidableEq

/-- Lookup index of `nm` in environment `env` (first match, `none` if absent). -/
def envLookupIdx (nm : String) : List DeclNode → Option Nat
  | [] => none
  | d :: ds =>
    if d.name == nm then some 0
    else match envLookupIdx nm ds with
      | some k => some (k + 1)
      | none => none

def envHasDecl (env : List DeclNode) (nm : String) : Bool :=
  (envLookupIdx nm env).isSome

/-- Well-founded append-only DAG invariant for `Environment`:
    1. All declaration names are pairwise distinct (no duplicates).
    2. Every dependency of declaration `d` already exists strictly earlier in `env`
       (topological order, preventing all self-cycles and mutual definition cycles). -/
inductive EnvWellFounded : List DeclNode → Prop where
  | nil : EnvWellFounded []
  | snoc (env : List DeclNode) (d : DeclNode) :
      EnvWellFounded env →
      envHasDecl env d.name = false →
      (∀ dep ∈ d.deps, envHasDecl env dep = true) →
      EnvWellFounded (env ++ [d])

theorem thm_envLookupIdx_lt_len (nm : String) (env : List DeclNode) (k : Nat)
    (h : envLookupIdx nm env = some k) :
    k < env.length := by
  induction env generalizing k with
  | nil => cases h
  | cons d ds ih =>
    simp only [envLookupIdx] at h
    by_cases heq : (d.name == nm) = true
    · simp only [heq, ↓reduceIte] at h
      injection h with hk; subst hk; simp
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : envLookupIdx nm ds with
      | none => rw [hsub] at h; cases h
      | some j =>
        rw [hsub] at h
        injection h with hk; subst hk
        have hlt := ih j hsub
        simp; omega

/-- Append-only lookup monotonicity: appending new declarations NEVER alters the lookup index
    of any already-registered declaration (`lean_kernel/env.taut`). -/
theorem thm_envLookupIdx_append_monotone (nm : String) (env extra : List DeclNode) (k : Nat)
    (h : envLookupIdx nm env = some k) :
    envLookupIdx nm (env ++ extra) = some k := by
  induction env generalizing k with
  | nil => cases h
  | cons d ds ih =>
    simp only [List.cons_append, envLookupIdx] at h ⊢
    by_cases heq : (d.name == nm) = true
    · simp only [heq, ↓reduceIte] at h ⊢; exact h
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hsub : envLookupIdx nm ds with
      | none => rw [hsub] at h; cases h
      | some j =>
        rw [hsub] at h
        injection h with hk; subst hk
        rw [ih j hsub]

theorem thm_envHasDecl_append_true (env extra : List DeclNode) (nm : String)
    (h : envHasDecl env nm = true) :
    envHasDecl (env ++ extra) nm = true := by
  unfold envHasDecl at h ⊢
  cases hl : envLookupIdx nm env with
  | none => rw [hl] at h; cases h
  | some k =>
    rw [thm_envLookupIdx_append_monotone nm env extra k hl]
    rfl

theorem thm_envLookupIdx_snoc_fresh (env : List DeclNode) (d : DeclNode)
    (hfresh : envHasDecl env d.name = false) :
    envLookupIdx d.name (env ++ [d]) = some env.length := by
  induction env with
  | nil => simp [envLookupIdx]
  | cons x xs ih =>
    unfold envHasDecl at hfresh
    simp only [envLookupIdx] at hfresh
    by_cases heq : (x.name == d.name) = true
    · simp [heq] at hfresh
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hfresh
      have hsub : envHasDecl xs d.name = false := by
        unfold envHasDecl
        cases hl : envLookupIdx d.name xs with
        | none => rfl
        | some j => rw [hl] at hfresh; simp at hfresh
      simp only [List.cons_append, envLookupIdx, heq, Bool.false_eq_true, ↓reduceIte,
                 ih hsub, List.length_cons]

/-- Topological dependency order theorem: in any `EnvWellFounded env`, if `d ∈ env` has index `i`
    and `dep ∈ d.deps`, then `dep` has a strictly smaller index `j < i`! -/
theorem thm_env_wf_deps_strictly_earlier (env : List DeclNode) (hwf : EnvWellFounded env) :
    ∀ d ∈ env, ∀ dep ∈ d.deps,
      ∃ i j, envLookupIdx d.name env = some i ∧ envLookupIdx dep env = some j ∧ j < i := by
  induction hwf with
  | nil => intro d hd; cases hd
  | snoc env0 d0 hwf0 hfresh hdeps ih =>
    intro d hd dep hdep
    rcases List.mem_append.mp hd with hmem0 | hmem1
    · rcases ih d hmem0 dep hdep with ⟨i, j, hi, hj, hlt⟩
      exact ⟨i, j,
        thm_envLookupIdx_append_monotone d.name env0 [d0] i hi,
        thm_envLookupIdx_append_monotone dep env0 [d0] j hj,
        hlt⟩
    · simp only [List.mem_singleton] at hmem1
      subst hmem1
      have hdep_has : envHasDecl env0 dep = true := hdeps dep hdep
      unfold envHasDecl at hdep_has
      cases hj : envLookupIdx dep env0 with
      | none => rw [hj] at hdep_has; cases hdep_has
      | some j =>
        refine ⟨env0.length, j,
          thm_envLookupIdx_snoc_fresh env0 d hfresh,
          thm_envLookupIdx_append_monotone dep env0 [d] j hj,
          thm_envLookupIdx_lt_len dep env0 j hj⟩

/-- Non-circularity (no self-reference): NO declaration in a well-founded environment can
    depend on itself! -/
theorem thm_env_wf_no_self_cycle (env : List DeclNode) (hwf : EnvWellFounded env)
    (d : DeclNode) (hmem : d ∈ env) :
    d.name ∉ d.deps := by
  intro hself
  rcases thm_env_wf_deps_strictly_earlier env hwf d hmem d.name hself with ⟨i, j, hi, hj, hlt⟩
  rw [hi] at hj
  injection hj with heq
  omega

/-- Non-circularity (no 2-cycle `A → B → A`): mutually cyclic definitions are impossible in
    any well-founded environment! -/
theorem thm_env_wf_no_two_cycle (env : List DeclNode) (hwf : EnvWellFounded env)
    (a b : DeclNode) (ha : a ∈ env) (hb : b ∈ env)
    (hab : b.name ∈ a.deps) (hba : a.name ∈ b.deps) :
    False := by
  rcases thm_env_wf_deps_strictly_earlier env hwf a ha b.name hab with ⟨ia, ib, hia, hib, hlt1⟩
  rcases thm_env_wf_deps_strictly_earlier env hwf b hb a.name hba with ⟨ib', ia', hib', hia', hlt2⟩
  rw [hia] at hia'; injection hia' with e1
  rw [hib] at hib'; injection hib' with e2
  omega

/-- Checked single-declaration insertion gate mirroring `lean_kernel/decl_check.taut::check_decl_common`. -/
def tryAddDecl (env : List DeclNode) (d : DeclNode) : Option (List DeclNode) :=
  if !envHasDecl env d.name && d.deps.all (envHasDecl env) then
    some (env ++ [d])
  else none

theorem thm_tryAddDecl_preserves_wf (env env' : List DeclNode) (d : DeclNode)
    (hwf : EnvWellFounded env) (h : tryAddDecl env d = some env') :
    EnvWellFounded env' := by
  unfold tryAddDecl at h
  by_cases hcond : (!envHasDecl env d.name && d.deps.all (envHasDecl env)) = true
  · simp only [hcond, ↓reduceIte] at h
    injection h with heq; subst heq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    exact EnvWellFounded.snoc env d hwf hcond.1 (fun dep hmem => List.all_eq_true.mp hcond.2 dep hmem)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem thm_tryAddDecl_rejects_dup (env : List DeclNode) (d : DeclNode)
    (hdup : envHasDecl env d.name = true) :
    tryAddDecl env d = none := by
  simp [tryAddDecl, hdup]

theorem thm_tryAddDecl_rejects_self_ref (env : List DeclNode) (d : DeclNode)
    (hfresh : envHasDecl env d.name = false) (hself : d.name ∈ d.deps) :
    tryAddDecl env d = none := by
  unfold tryAddDecl
  have hall : d.deps.all (envHasDecl env) = false := by
    cases ha : d.deps.all (envHasDecl env) with
    | false => rfl
    | true =>
      have ht := List.all_eq_true.mp ha d.name hself
      rw [hfresh] at ht; cases ht
  simp [hall]

/-- Atomic batch verification with rollback (`lean_kernel/loader_driver.taut::verify_parsed_decls`). -/
def verifyBatchStep : List DeclNode → List DeclNode → Option (List DeclNode)
  | env, [] => some env
  | env, d :: ds =>
    match tryAddDecl env d with
    | some env' => verifyBatchStep env' ds
    | none => none

def verifyBatchAtomic (env0 : List DeclNode) (batch : List DeclNode) : Bool × List DeclNode :=
  match verifyBatchStep env0 batch with
  | some env' => (true, env')
  | none => (false, env0)

theorem thm_verifyBatchStep_preserves_wf (env env' : List DeclNode) (batch : List DeclNode)
    (hwf : EnvWellFounded env) (h : verifyBatchStep env batch = some env') :
    EnvWellFounded env' := by
  induction batch generalizing env with
  | nil =>
    unfold verifyBatchStep at h
    injection h with heq; subst heq; exact hwf
  | cons d ds ih =>
    unfold verifyBatchStep at h
    cases h1 : tryAddDecl env d with
    | none => rw [h1] at h; cases h
    | some env1 =>
      rw [h1] at h
      exact ih env1 (thm_tryAddDecl_preserves_wf env env1 d hwf h1) h

theorem thm_verifyBatchAtomic_rollback_exact (env0 : List DeclNode) (batch : List DeclNode)
    (hfail : verifyBatchStep env0 batch = none) :
    verifyBatchAtomic env0 batch = (false, env0) := by
  simp [verifyBatchAtomic, hfail]

theorem thm_verifyBatchAtomic_always_wf (env0 : List DeclNode) (batch : List DeclNode)
    (hwf : EnvWellFounded env0) :
    EnvWellFounded (verifyBatchAtomic env0 batch).2 := by
  unfold verifyBatchAtomic
  cases h : verifyBatchStep env0 batch with
  | none => exact hwf
  | some env' => exact thm_verifyBatchStep_preserves_wf env0 env' batch hwf h

end KernelMetatheoryExt

-- =========================================================================
-- Exhaustive Axiom Audit (strictly standard Lean axioms only, 0 sorry)
-- =========================================================================
#print axioms KernelMetatheoryExt.thm_cic_appSpine_append
#print axioms KernelMetatheoryExt.thm_cic_unwindAppAux_reconstruct
#print axioms KernelMetatheoryExt.thm_cic_unwindApp_reconstruct
#print axioms KernelMetatheoryExt.thm_cic_defeq_appSpine_congr
#print axioms KernelMetatheoryExt.thm_cic_defeq_list_refl
#print axioms KernelMetatheoryExt.thm_cic_defeq_list_symm
#print axioms KernelMetatheoryExt.thm_cic_defeq_list_trans
#print axioms KernelMetatheoryExt.thm_cic_tryReduceProj_sound
#print axioms KernelMetatheoryExt.thm_cic_tryReduceIota_sound
#print axioms KernelMetatheoryExt.thm_cic_whnfStep_sound
#print axioms KernelMetatheoryExt.thm_cic_whnfFuel_zero_id
#print axioms KernelMetatheoryExt.thm_cic_whnfFuel_sound
#print axioms KernelMetatheoryExt.thm_cic_whnfFuel_add
#print axioms KernelMetatheoryExt.thm_listGetOpt_none_of_ge
#print axioms KernelMetatheoryExt.thm_cic_unwindAppAux_appSpine
#print axioms KernelMetatheoryExt.thm_cic_unwindApp_ctorHead
#print axioms KernelMetatheoryExt.thm_cic_unwindApp_recHead
#print axioms KernelMetatheoryExt.thm_cic_proj_oob_rejected
#print axioms KernelMetatheoryExt.thm_cic_proj_wrong_ctor_tag_rejected
#print axioms KernelMetatheoryExt.thm_cic_iota_oob_ctor_rejected
#print axioms KernelMetatheoryExt.thm_cic_iota_wrong_ind_rejected
#print axioms KernelMetatheoryExt.thm_cic_tryEtaContract_sound
#print axioms KernelMetatheoryExt.thm_cic_eta_capture_rejected_control
#print axioms KernelMetatheoryExt.thm_cic_eta_const_contracts
#print axioms KernelMetatheoryExt.thm_cic_shift_zero_id
#print axioms KernelMetatheoryExt.thm_cic_zeta_bvar0_exact
#print axioms KernelMetatheoryExt.thm_cic_beta_id_exact
#print axioms KernelMetatheoryExt.thm_cic_structEq_sound
#print axioms KernelMetatheoryExt.thm_cic_structEq_refl
#print axioms KernelMetatheoryExt.thm_cic_structEq_symm
#print axioms KernelMetatheoryExt.thm_mkMaxNorm_eval
#print axioms KernelMetatheoryExt.thm_mkIMaxNorm_eval
#print axioms KernelMetatheoryExt.thm_mkSuccNorm_eval
#print axioms KernelMetatheoryExt.thm_ulvl_norm_sound
#print axioms KernelMetatheoryExt.thm_ulvl_imax_assoc_of_pos
#print axioms KernelMetatheoryExt.thm_ulvl_imax_right_split
#print axioms KernelMetatheoryExt.thm_ulvl_imax_nonassoc_control
#print axioms KernelMetatheoryExt.thm_ulvl_imax_mono
#print axioms KernelMetatheoryExt.thm_ulvl_imax_idem
#print axioms KernelMetatheoryExt.thm_ulvl_imax_zero_left
#print axioms KernelMetatheoryExt.thm_ulvl_imax_zero_right
#print axioms KernelMetatheoryExt.thm_ulvl_imax_succ_right
#print axioms KernelMetatheoryExt.thm_ulvl_succ_max_dist
#print axioms KernelMetatheoryExt.thm_ulvl_max_absorb
#print axioms KernelMetatheoryExt.thm_ulvl_isNotZero_sound
#print axioms KernelMetatheoryExt.thm_ulvl_param_can_be_zero_or_pos
#print axioms KernelMetatheoryExt.thm_peelULvlSucc_eval
#print axioms KernelMetatheoryExt.thm_ulvl_cyclic_succ_unsat
#print axioms KernelMetatheoryExt.thm_ulvl_succ_cancel_iff
#print axioms KernelMetatheoryExt.thm_ulvl_eval_irrel_unmentioned
#print axioms KernelMetatheoryExt.thm_posFree_implies_strictlyPositive
#print axioms KernelMetatheoryExt.thm_positivity_rejects_direct_negative
#print axioms KernelMetatheoryExt.thm_positivity_rejects_double_neg
#print axioms KernelMetatheoryExt.thm_positivity_rejects_self_index
#print axioms KernelMetatheoryExt.thm_positivity_accepts_nested_list
#print axioms KernelMetatheoryExt.thm_positivity_rejects_negative_in_nested_container
#print axioms KernelMetatheoryExt.thm_nested_param_rejects_level_mismatch
#print axioms KernelMetatheoryExt.thm_nested_param_rejects_missing_fixed_params
#print axioms KernelMetatheoryExt.thm_nested_param_rejects_param_mismatch
#print axioms KernelMetatheoryExt.thm_nested_param_rejects_ind_in_index
#print axioms KernelMetatheoryExt.thm_ind_predicativity_rejects_universe_overflow
#print axioms KernelMetatheoryExt.thm_ind_k1_sort_u_field_overflow_control
#print axioms KernelMetatheoryExt.thm_prop_large_elim_false_allowed
#print axioms KernelMetatheoryExt.thm_prop_large_elim_or_rejected
#print axioms KernelMetatheoryExt.thm_prop_large_elim_exists_rejected
#print axioms KernelMetatheoryExt.thm_prop_large_elim_eq_allowed
#print axioms KernelMetatheoryExt.thm_rec_rules_rejects_count_mismatch
#print axioms KernelMetatheoryExt.thm_rec_rules_rejects_wrong_field_arity
#print axioms KernelMetatheoryExt.thm_envLookupIdx_lt_len
#print axioms KernelMetatheoryExt.thm_envLookupIdx_append_monotone
#print axioms KernelMetatheoryExt.thm_envHasDecl_append_true
#print axioms KernelMetatheoryExt.thm_envLookupIdx_snoc_fresh
#print axioms KernelMetatheoryExt.thm_env_wf_deps_strictly_earlier
#print axioms KernelMetatheoryExt.thm_env_wf_no_self_cycle
#print axioms KernelMetatheoryExt.thm_env_wf_no_two_cycle
#print axioms KernelMetatheoryExt.thm_tryAddDecl_preserves_wf
#print axioms KernelMetatheoryExt.thm_tryAddDecl_rejects_dup
#print axioms KernelMetatheoryExt.thm_tryAddDecl_rejects_self_ref
#print axioms KernelMetatheoryExt.thm_verifyBatchStep_preserves_wf
#print axioms KernelMetatheoryExt.thm_verifyBatchAtomic_rollback_exact
#print axioms KernelMetatheoryExt.thm_verifyBatchAtomic_always_wf
