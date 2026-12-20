-- lean_front/prelude/tautlin.lean
-- 0-Axiom Kernel-Checked `TautLin` Reflective Linear Integer Arithmetic Proof Engine.
-- Enables `omega` / `linarith` to synthesize genuine `lean_kernel`-verified proof terms
-- with ZERO `Taut.CertifiedOmega`, ZERO `Classical.choice`, ZERO `propext` (axioms = []).

theorem Nat.eq_of_beq (a b : Nat) (h : Nat.beq a b = true) : a = b := by
  revert h; revert b
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => intro _; rfl
    | succ k => intro h; exfalso; exact Bool.false_ne_true h
  | succ n ih =>
    intro b
    cases b with
    | zero => intro h; exfalso; exact Bool.false_ne_true h
    | succ k => intro h; exact Nat.succ_congr n k (ih k h)

theorem Int.eq_of_beq {x y : Int} (h : Int.beq x y = true) : x = y := by
  revert h
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => intro h; rw [Nat.eq_of_beq a b h]
    | negSucc b => intro h; exfalso; exact Bool.false_ne_true h
  | negSucc a =>
    cases y with
    | ofNat b => intro h; exfalso; exact Bool.false_ne_true h
    | negSucc b => intro h; rw [Nat.eq_of_beq a b h]

theorem Int.add_add_add_comm (a b c d : Int) :
    Int.add (Int.add a b) (Int.add c d) = Int.add (Int.add a c) (Int.add b d) := by
  rw [Int.add_assoc, ← Int.add_assoc b c d, Int.add_comm b c, Int.add_assoc c b d, ← Int.add_assoc]

theorem Int.neg_one_mul (x : Int) : Int.mul (Int.negSucc 0) x = Int.neg x := by
  have h : Int.negSucc 0 = Int.neg (Int.ofNat 1) := rfl
  rw [h, Int.neg_mul, Int.one_mul]

theorem Int.sub_add_cancel (a b : Int) : Int.add (Int.sub a b) b = a := by
  dsimp only [Int.sub]; rw [Int.add_assoc, Int.neg_add_cancel, Int.add_zero]

theorem Int.add_sub_cancel (a b : Int) : Int.sub (Int.add a b) b = a := by
  dsimp only [Int.sub]; rw [Int.add_assoc, Int.add_neg_cancel, Int.add_zero]

theorem Int.ofNat_sub_of_le {a b : Nat} (h : Nat.le b a) :
    Int.ofNat (Nat.sub a b) = Int.sub (Int.ofNat a) (Int.ofNat b) := by
  dsimp only [Int.sub]; rw [Int.neg_eq_subNatNat]; dsimp only [Int.posPart, Int.negPart]
  change Int.subNatNat (Nat.sub a b) 0 = Int.add (Int.subNatNat a 0) (Int.subNatNat 0 b)
  rw [Int.subNatNat_add, Nat.add_zero, Nat.zero_add]
  apply Int.subNatNat_eq_of_add_eq
  rw [Nat.sub_add_cancel h, Nat.add_zero]

theorem Int.ofNat_sub_of_lt {a b : Nat} (h : Nat.lt a b) :
    Int.ofNat (Nat.sub a b) = Int.ofNat 0 := by
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]

def TautLin.getAt (i : Nat) (env : List Int) : Int :=
  @Nat.rec (fun _ => List Int -> Int)
    (fun xs => @List.rec Int (fun _ => Int) (Int.ofNat 0) (fun v _ _ => v) xs)
    (fun _ ih xs => @List.rec Int (fun _ => Int) (Int.ofNat 0) (fun _ vs _ => ih vs) xs)
    i env

def TautLin.unitCoeff (i : Nat) : List Int :=
  @Nat.rec (fun _ => List Int)
    (List.cons (Int.ofNat 1) List.nil)
    (fun _ ih => List.cons (Int.ofNat 0) ih)
    i

def TautLin.eval (env : List Int) (cs : List Int) : Int :=
  @List.rec Int (fun _ => List Int -> Int)
    (fun _ => Int.ofNat 0)
    (fun c _ ih es => @List.rec Int (fun _ => Int) (Int.ofNat 0) (fun v vs _ => Int.add (Int.mul c v) (ih vs)) es)
    cs env

def TautLin.evalPoly (env cs : List Int) (k : Int) : Int := Int.add (TautLin.eval env cs) k

def TautLin.addCoeffs (a b : List Int) : List Int :=
  @List.rec Int (fun _ => List Int -> List Int)
    (fun bs => bs)
    (fun x xs ih bs => @List.rec Int (fun _ => List Int) (List.cons x xs) (fun y ys _ => List.cons (Int.add x y) (ih ys)) bs)
    a b

def TautLin.scaleCoeffs (k : Int) (a : List Int) : List Int :=
  @List.rec Int (fun _ => List Int) List.nil (fun x _ ih => List.cons (Int.mul k x) ih) a

def TautLin.allZero (a : List Int) : Bool :=
  @List.rec Int (fun _ => Bool) true (fun x _ ih => Bool.and (Int.beq x (Int.ofNat 0)) ih) a

theorem TautLin.eval_unit (i : Nat) (env : List Int) :
    TautLin.eval env (TautLin.unitCoeff i) = TautLin.getAt i env := by
  revert env
  induction i with
  | zero =>
    intro env
    cases env with
    | nil => rfl
    | cons v vs => dsimp only [TautLin.eval, TautLin.unitCoeff, TautLin.getAt]; rw [Int.one_mul, Int.add_zero]
  | succ k ih =>
    intro env
    cases env with
    | nil => rfl
    | cons v vs => dsimp only [TautLin.eval, TautLin.unitCoeff, TautLin.getAt]; rw [Int.zero_mul, Int.zero_add]; exact ih vs

theorem TautLin.eval_add (a b env : List Int) :
    TautLin.eval env (TautLin.addCoeffs a b) = Int.add (TautLin.eval env a) (TautLin.eval env b) := by
  revert env; revert b
  induction a with
  | nil => intro b; intro env; dsimp only [TautLin.addCoeffs, TautLin.eval]; rw [Int.zero_add]
  | cons x xs ih =>
    intro b; intro env
    cases b with
    | nil => dsimp only [TautLin.addCoeffs, TautLin.eval]; rw [Int.add_zero]
    | cons y ys =>
      cases env with
      | nil => rfl
      | cons v vs =>
        dsimp only [TautLin.addCoeffs, TautLin.eval]
        rw [Int.add_mul, ih ys vs, Int.add_add_add_comm]

theorem TautLin.eval_scale (k : Int) (a env : List Int) :
    TautLin.eval env (TautLin.scaleCoeffs k a) = Int.mul k (TautLin.eval env a) := by
  revert env
  induction a with
  | nil => intro env; dsimp only [TautLin.scaleCoeffs, TautLin.eval]; rw [Int.mul_zero]
  | cons x xs ih =>
    intro env
    cases env with
    | nil => dsimp only [TautLin.scaleCoeffs, TautLin.eval]; rw [Int.mul_zero]
    | cons v vs =>
      dsimp only [TautLin.scaleCoeffs, TautLin.eval]
      rw [Int.mul_add, Int.mul_assoc, ih vs]

theorem TautLin.eval_allZero (a env : List Int) (h : TautLin.allZero a = true) :
    TautLin.eval env a = Int.ofNat 0 := by
  revert h; revert env
  induction a with
  | nil => intro env; intro _; rfl
  | cons x xs ih =>
    intro env; intro h
    cases env with
    | nil => rfl
    | cons v vs =>
      have h' : Bool.and (Int.beq x (Int.ofNat 0)) (TautLin.allZero xs) = true := h
      have hx : x = Int.ofNat 0 := Int.eq_of_beq (Bool.and_left h')
      have hxs : TautLin.allZero xs = true := Bool.and_right h'
      dsimp only [TautLin.eval]
      rw [hx, Int.zero_mul, Int.zero_add, ih vs hxs]

theorem TautLin.norm_const (env : List Int) (k : Int) : k = TautLin.evalPoly env List.nil k := by
  dsimp only [TautLin.evalPoly, TautLin.eval]; rw [Int.zero_add]

theorem TautLin.norm_var (env : List Int) (i : Nat) :
    TautLin.getAt i env = TautLin.evalPoly env (TautLin.unitCoeff i) (Int.ofNat 0) := by
  dsimp only [TautLin.evalPoly]; rw [Int.add_zero, TautLin.eval_unit]

theorem TautLin.norm_cast {env : List Int} {a : Int} {c1 c2 : List Int} {k1 k2 : Int}
    (hc : c1 = c2) (hk : k1 = k2) (h : a = TautLin.evalPoly env c1 k1) : a = TautLin.evalPoly env c2 k2 := by
  rw [← hc, ← hk]; exact h

theorem TautLin.norm_add {env : List Int} {a b : Int} {c1 c2 : List Int} {k1 k2 : Int}
    (ha : a = TautLin.evalPoly env c1 k1) (hb : b = TautLin.evalPoly env c2 k2) :
    Int.add a b = TautLin.evalPoly env (TautLin.addCoeffs c1 c2) (Int.add k1 k2) := by
  rw [ha, hb]; dsimp only [TautLin.evalPoly]; rw [TautLin.eval_add, Int.add_add_add_comm]

theorem TautLin.norm_neg {env : List Int} {a : Int} {cs : List Int} {k : Int}
    (ha : a = TautLin.evalPoly env cs k) :
    Int.neg a = TautLin.evalPoly env (TautLin.scaleCoeffs (Int.negSucc 0) cs) (Int.neg k) := by
  rw [ha]; dsimp only [TautLin.evalPoly]; rw [TautLin.eval_scale, Int.neg_one_mul, Int.neg_add]

theorem TautLin.norm_sub {env : List Int} {a b : Int} {c1 c2 : List Int} {k1 k2 : Int}
    (ha : a = TautLin.evalPoly env c1 k1) (hb : b = TautLin.evalPoly env c2 k2) :
    Int.sub a b = TautLin.evalPoly env (TautLin.addCoeffs c1 (TautLin.scaleCoeffs (Int.negSucc 0) c2)) (Int.sub k1 k2) :=
  TautLin.norm_add ha (TautLin.norm_neg hb)

theorem TautLin.norm_mul_l {env : List Int} {a : Int} {cs : List Int} {k : Int} (c : Int)
    (ha : a = TautLin.evalPoly env cs k) :
    Int.mul c a = TautLin.evalPoly env (TautLin.scaleCoeffs c cs) (Int.mul c k) := by
  rw [ha]; dsimp only [TautLin.evalPoly]; rw [TautLin.eval_scale, Int.mul_add]

theorem TautLin.norm_mul_r {env : List Int} {a : Int} {cs : List Int} {k : Int} (c : Int)
    (ha : a = TautLin.evalPoly env cs k) :
    Int.mul a c = TautLin.evalPoly env (TautLin.scaleCoeffs c cs) (Int.mul c k) := by
  rw [Int.mul_comm]; exact TautLin.norm_mul_l c ha

theorem TautLin.le_of_norm {env : List Int} {a b : Int} {c1 c2 : List Int} {k1 k2 : Int}
    (ha : a = TautLin.evalPoly env c1 k1) (hb : b = TautLin.evalPoly env c2 k2) (h : Int.le a b) :
    Int.le (TautLin.eval env (TautLin.addCoeffs c1 (TautLin.scaleCoeffs (Int.negSucc 0) c2))) (Int.sub k2 k1) := by
  rw [ha, hb] at h
  have h1 := Int.add_le_add_right h (Int.add (Int.neg (TautLin.eval env c2)) (Int.neg k1))
  have hL : Int.add (TautLin.evalPoly env c1 k1) (Int.add (Int.neg (TautLin.eval env c2)) (Int.neg k1)) =
      TautLin.eval env (TautLin.addCoeffs c1 (TautLin.scaleCoeffs (Int.negSucc 0) c2)) := by
    dsimp only [TautLin.evalPoly]
    rw [TautLin.eval_add, TautLin.eval_scale, Int.neg_one_mul, Int.add_add_add_comm, Int.add_neg_cancel, Int.add_zero]
  have hR : Int.add (TautLin.evalPoly env c2 k2) (Int.add (Int.neg (TautLin.eval env c2)) (Int.neg k1)) =
      Int.sub k2 k1 := by
    dsimp only [TautLin.evalPoly, Int.sub]
    rw [Int.add_add_add_comm, Int.add_neg_cancel, Int.zero_add]
  rw [hL, hR] at h1; exact h1

theorem TautLin.lt_of_norm {env : List Int} {a b : Int} {c1 c2 : List Int} {k1 k2 : Int}
    (ha : a = TautLin.evalPoly env c1 k1) (hb : b = TautLin.evalPoly env c2 k2) (h : Int.lt a b) :
    Int.lt (TautLin.eval env (TautLin.addCoeffs c1 (TautLin.scaleCoeffs (Int.negSucc 0) c2))) (Int.sub k2 k1) := by
  rw [ha, hb] at h
  have h1 := Int.add_le_add_right h (Int.add (Int.neg (TautLin.eval env c2)) (Int.neg k1))
  have hL : Int.add (Int.add (TautLin.evalPoly env c1 k1) (Int.ofNat 1)) (Int.add (Int.neg (TautLin.eval env c2)) (Int.neg k1)) =
      Int.add (TautLin.eval env (TautLin.addCoeffs c1 (TautLin.scaleCoeffs (Int.negSucc 0) c2))) (Int.ofNat 1) := by
    dsimp only [TautLin.evalPoly]
    rw [TautLin.eval_add, TautLin.eval_scale, Int.neg_one_mul]
    rw [Int.add_comm (Int.add (TautLin.eval env c1) k1) (Int.ofNat 1), Int.add_assoc (Int.ofNat 1)]
    rw [Int.add_add_add_comm (TautLin.eval env c1) k1, Int.add_neg_cancel, Int.add_zero, Int.add_comm]
  have hR : Int.add (TautLin.evalPoly env c2 k2) (Int.add (Int.neg (TautLin.eval env c2)) (Int.neg k1)) =
      Int.sub k2 k1 := by
    dsimp only [TautLin.evalPoly, Int.sub]
    rw [Int.add_add_add_comm, Int.add_neg_cancel, Int.zero_add]
  rw [hL, hR] at h1; exact h1

theorem TautLin.diseq_of_norm {env : List Int} {a b : Int} {c1 c2 : List Int} {k1 k2 : Int}
    (ha : a = TautLin.evalPoly env c1 k1) (hb : b = TautLin.evalPoly env c2 k2) (h : ¬ (a = b)) :
    ¬ (TautLin.eval env (TautLin.addCoeffs c1 (TautLin.scaleCoeffs (Int.negSucc 0) c2)) = Int.sub k2 k1) := by
  intro heq; apply h
  rw [ha, hb]; dsimp only [TautLin.evalPoly]
  rw [TautLin.eval_add, TautLin.eval_scale, Int.neg_one_mul] at heq
  have h1 : Int.add (Int.add (TautLin.eval env c1) (Int.neg (TautLin.eval env c2))) (Int.add (TautLin.eval env c2) k1) =
      Int.add (Int.sub k2 k1) (Int.add (TautLin.eval env c2) k1) := by rw [heq]
  have hL : Int.add (Int.add (TautLin.eval env c1) (Int.neg (TautLin.eval env c2))) (Int.add (TautLin.eval env c2) k1) =
      Int.add (TautLin.eval env c1) k1 := by
    rw [Int.add_assoc, ← Int.add_assoc (Int.neg (TautLin.eval env c2)), Int.neg_add_cancel, Int.zero_add]
  have hR : Int.add (Int.sub k2 k1) (Int.add (TautLin.eval env c2) k1) = Int.add (TautLin.eval env c2) k2 := by
    rw [Int.add_comm (TautLin.eval env c2) k1, ← Int.add_assoc, Int.sub_add_cancel, Int.add_comm]
  rw [hL, hR] at h1; exact h1

theorem TautLin.cast_le {env : List Int} {c1 c2 : List Int} {r1 r2 : Int}
    (hc : c1 = c2) (hr : r1 = r2) (h : Int.le (TautLin.eval env c1) r1) : Int.le (TautLin.eval env c2) r2 := by
  rw [← hc, ← hr]; exact h

theorem TautLin.cast_lt {env : List Int} {c1 c2 : List Int} {r1 r2 : Int}
    (hc : c1 = c2) (hr : r1 = r2) (h : Int.lt (TautLin.eval env c1) r1) : Int.lt (TautLin.eval env c2) r2 := by
  rw [← hc, ← hr]; exact h

theorem TautLin.cast_diseq {env : List Int} {c1 c2 : List Int} {r1 r2 : Int}
    (hc : c1 = c2) (hr : r1 = r2) (h : ¬ (TautLin.eval env c1 = r1)) : ¬ (TautLin.eval env c2 = r2) := by
  rw [← hc, ← hr]; exact h

theorem TautLin.strict_to_le {env cs : List Int} {r : Int} (h : Int.lt (TautLin.eval env cs) r) :
    Int.le (TautLin.eval env cs) (Int.sub r (Int.ofNat 1)) := by
  have s := Int.add_le_add_right h (Int.neg (Int.ofNat 1))
  rw [Int.add_assoc, Int.add_neg_cancel, Int.add_zero] at s
  exact s

theorem TautLin.scale_le {env cs : List Int} {r : Int} (w : Nat) (h : Int.le (TautLin.eval env cs) r) :
    Int.le (TautLin.eval env (TautLin.scaleCoeffs (Int.ofNat w) cs)) (Int.mul (Int.ofNat w) r) := by
  rw [TautLin.eval_scale]; exact Int.mul_le_mul_ofNat_left w h

theorem TautLin.scale_lt {env cs : List Int} {r : Int} {w : Nat} (hw : Nat.lt 0 w) (h : Int.lt (TautLin.eval env cs) r) :
    Int.lt (TautLin.eval env (TautLin.scaleCoeffs (Int.ofNat w) cs)) (Int.mul (Int.ofNat w) r) := by
  rw [TautLin.eval_scale]; exact Int.mul_lt_mul_ofNat_left hw h

theorem TautLin.add_le_le {env c1 c2 : List Int} {r1 r2 : Int}
    (h1 : Int.le (TautLin.eval env c1) r1) (h2 : Int.le (TautLin.eval env c2) r2) :
    Int.le (TautLin.eval env (TautLin.addCoeffs c1 c2)) (Int.add r1 r2) := by
  rw [TautLin.eval_add]; exact Int.add_le_add h1 h2

theorem TautLin.add_le_lt {env c1 c2 : List Int} {r1 r2 : Int}
    (h1 : Int.le (TautLin.eval env c1) r1) (h2 : Int.lt (TautLin.eval env c2) r2) :
    Int.lt (TautLin.eval env (TautLin.addCoeffs c1 c2)) (Int.add r1 r2) := by
  rw [TautLin.eval_add]
  have s := Int.add_le_add h1 h2
  rw [← Int.add_assoc] at s
  exact s

theorem TautLin.add_lt_le {env c1 c2 : List Int} {r1 r2 : Int}
    (h1 : Int.lt (TautLin.eval env c1) r1) (h2 : Int.le (TautLin.eval env c2) r2) :
    Int.lt (TautLin.eval env (TautLin.addCoeffs c1 c2)) (Int.add r1 r2) := by
  rw [TautLin.eval_add]
  have s := Int.add_le_add h1 h2
  rw [Int.add_assoc, Int.add_comm (Int.ofNat 1), ← Int.add_assoc] at s
  exact s

theorem TautLin.add_lt_lt {env c1 c2 : List Int} {r1 r2 : Int}
    (h1 : Int.lt (TautLin.eval env c1) r1) (h2 : Int.lt (TautLin.eval env c2) r2) :
    Int.lt (TautLin.eval env (TautLin.addCoeffs c1 c2)) (Int.add r1 r2) :=
  TautLin.add_le_lt (Int.le_of_lt h1) h2

theorem TautLin.gcd_tighten {env cs cs' : List Int} {r : Int} (d : Nat) (hd : Nat.lt 0 d)
    (hdiv : TautLin.scaleCoeffs (Int.ofNat d) cs' = cs) (h : Int.le (TautLin.eval env cs) r) :
    Int.le (TautLin.eval env cs') (Int.div r (Int.ofNat d)) := by
  rw [← hdiv, TautLin.eval_scale] at h
  exact Int.le_ediv_of_mul_le_nat hd h

theorem TautLin.neg_gt_to_lt {env cs : List Int} {k : Int} (h : Int.lt k (TautLin.eval env cs)) :
    Int.lt (TautLin.eval env (TautLin.scaleCoeffs (Int.negSucc 0) cs)) (Int.neg k) := by
  rw [TautLin.eval_scale, Int.neg_one_mul]
  have s := Int.add_le_add_right h (Int.add (Int.neg k) (Int.neg (TautLin.eval env cs)))
  have hL : Int.add (Int.add k (Int.ofNat 1)) (Int.add (Int.neg k) (Int.neg (TautLin.eval env cs))) =
      Int.add (Int.neg (TautLin.eval env cs)) (Int.ofNat 1) := by
    rw [Int.add_add_add_comm, Int.add_neg_cancel, Int.zero_add, Int.add_comm]
  have hR : Int.add (TautLin.eval env cs) (Int.add (Int.neg k) (Int.neg (TautLin.eval env cs))) = Int.neg k := by
    rw [Int.add_comm (Int.neg k), ← Int.add_assoc, Int.add_neg_cancel, Int.zero_add]
  rw [hL, hR] at s; exact s

theorem TautLin.neg_gt_to_le {env cs : List Int} {k : Int} (h : Int.lt k (TautLin.eval env cs)) :
    Int.le (TautLin.eval env (TautLin.scaleCoeffs (Int.negSucc 0) cs)) (Int.sub (Int.neg k) (Int.ofNat 1)) :=
  TautLin.strict_to_le (TautLin.neg_gt_to_lt h)

theorem TautLin.farkas_le_false {env cs : List Int} {r : Int}
    (hz : TautLin.allZero cs = true) (hneg : Int.ble (Int.ofNat 0) r = false)
    (h : Int.le (TautLin.eval env cs) r) : False := by
  rw [TautLin.eval_allZero cs env hz] at h
  dsimp only [Int.le] at h
  rw [hneg] at h
  exact Bool.false_ne_true h

theorem TautLin.farkas_lt_false {env cs : List Int} {r : Int}
    (hz : TautLin.allZero cs = true) (hle : Int.ble (Int.ofNat 1) r = false)
    (h : Int.lt (TautLin.eval env cs) r) : False := by
  rw [TautLin.eval_allZero cs env hz] at h
  dsimp only [Int.lt, Int.le] at h
  rw [hle] at h
  exact Bool.false_ne_true h

theorem TautLin.by_contra_int_eq {a b : Int} (h : (¬ (a = b)) -> False) : a = b := by
  have hc := Int.le_or_gt a b
  cases hc with
  | inl h1 =>
    have hc2 := Int.le_or_gt b a
    cases hc2 with
    | inl h2 => exact Int.le_antisymm h1 h2
    | inr hgt =>
      exfalso; apply h; intro heq; rw [heq] at hgt; exact Int.not_lt_self b hgt
  | inr hgt =>
    exfalso; apply h; intro heq; rw [heq] at hgt; exact Int.not_lt_self b hgt

theorem TautLin.by_contra_nat_eq {a b : Nat} (h : (¬ (a = b)) -> False) : a = b := by
  have hc := Nat.le_or_gt a b
  cases hc with
  | inl h1 =>
    have hc2 := Nat.le_or_gt b a
    cases hc2 with
    | inl h2 => exact Nat.le_antisymm h1 h2
    | inr hgt =>
      exfalso; apply h; intro heq; rw [heq] at hgt; exact Nat.not_le_of_gt hgt (Nat.le_refl b)
  | inr hgt =>
    exfalso; apply h; intro heq; rw [heq] at hgt; exact Nat.not_le_of_gt hgt (Nat.le_refl b)

theorem TautLin.int_em_eq (a b : Int) : a = b ∨ ¬ (a = b) := by
  have hc := Int.le_or_gt a b
  cases hc with
  | inl h1 =>
    have hc2 := Int.le_or_gt b a
    cases hc2 with
    | inl h2 => left; exact Int.le_antisymm h1 h2
    | inr hgt => right; intro heq; rw [heq] at hgt; exact Int.not_lt_self b hgt
  | inr hgt => right; intro heq; rw [heq] at hgt; exact Int.not_lt_self b hgt

theorem TautLin.int_em_le (a b : Int) : Int.le a b ∨ ¬ (Int.le a b) := by
  have hc := Int.le_or_gt a b
  cases hc with
  | inl h => left; exact h
  | inr h => right; exact Int.not_le_of_gt h

theorem TautLin.int_em_lt (a b : Int) : Int.lt a b ∨ ¬ (Int.lt a b) := by
  have hc := Int.le_or_gt b a
  cases hc with
  | inl h => right; intro hlt; exact Int.not_le_of_gt hlt h
  | inr h => left; exact h

theorem TautLin.nat_em_eq (a b : Nat) : a = b ∨ ¬ (a = b) := by
  have hc := Nat.le_or_gt a b
  cases hc with
  | inl h1 =>
    have hc2 := Nat.le_or_gt b a
    cases hc2 with
    | inl h2 => left; exact Nat.le_antisymm h1 h2
    | inr hgt => right; intro heq; rw [heq] at hgt; exact Nat.not_le_of_gt hgt (Nat.le_refl b)
  | inr hgt => right; intro heq; rw [heq] at hgt; exact Nat.not_le_of_gt hgt (Nat.le_refl b)

theorem TautLin.nat_em_le (a b : Nat) : Nat.le a b ∨ ¬ (Nat.le a b) := by
  have hc := Nat.le_or_gt a b
  cases hc with
  | inl h => left; exact h
  | inr h => right; exact Nat.not_le_of_gt h

theorem TautLin.nat_em_lt (a b : Nat) : Nat.lt a b ∨ ¬ (Nat.lt a b) := by
  have hc := Nat.le_or_gt b a
  cases hc with
  | inl h => right; intro hlt; exact Nat.not_le_of_gt hlt h
  | inr h => left; exact h

theorem Nat.lt_of_not_le {a b : Nat} (h : ¬ (Nat.le a b)) : Nat.lt b a := by
  have hc := Nat.le_or_gt a b
  cases hc with
  | inl hle => exfalso; exact h hle
  | inr hlt => exact hlt

theorem TautLin.bool_em_eq (a b : Bool) : a = b ∨ ¬ (a = b) := by
  cases a with
  | false =>
    cases b with
    | false => left; rfl
    | true => right; intro h; exact Bool.false_ne_true h
  | true =>
    cases b with
    | false => right; intro h; exact Bool.false_ne_true (Eq.symm h)
    | true => left; rfl

theorem TautLin.em_not {P : Prop} (h : P ∨ ¬ P) : ¬ P ∨ ¬ (¬ P) := by
  cases h with
  | inl hp => right; intro hnp; exact hnp hp
  | inr hnp => left; exact hnp

theorem TautLin.em_and {P Q : Prop} (hp : P ∨ ¬ P) (hq : Q ∨ ¬ Q) : (P ∧ Q) ∨ ¬ (P ∧ Q) := by
  cases hp with
  | inl p =>
    cases hq with
    | inl q => left; exact And.intro p q
    | inr nq => right; intro hab; exact nq (And.right hab)
  | inr np => right; intro hab; exact np (And.left hab)

theorem TautLin.em_or {P Q : Prop} (hp : P ∨ ¬ P) (hq : Q ∨ ¬ Q) : (P ∨ Q) ∨ ¬ (P ∨ Q) := by
  cases hp with
  | inl p => left; left; exact p
  | inr np =>
    cases hq with
    | inl q => left; right; exact q
    | inr nq =>
      right; intro hab
      cases hab with
      | inl p => exact np p
      | inr q => exact nq q

theorem TautLin.not_and_to_or {P Q : Prop} (hp : P ∨ ¬ P) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q := by
  cases hp with
  | inl p => right; intro q; exact h (And.intro p q)
  | inr np => left; exact np

theorem TautLin.of_not_not {P : Prop} (hp : P ∨ ¬ P) (h : ¬ (¬ P)) : P := by
  cases hp with
  | inl p => exact p
  | inr np => exfalso; exact h np

theorem TautLin.not_or_left {P Q : Prop} (h : ¬ (P ∨ Q)) : ¬ P :=
  fun p => h (Or.inl p)

theorem TautLin.not_or_right {P Q : Prop} (h : ¬ (P ∨ Q)) : ¬ Q :=
  fun q => h (Or.inr q)

theorem TautLin.or_of_not_em {P Q : Prop} (hp : P ∨ ¬ P) (hq : P → Q) : (¬ P) ∨ Q := by
  cases hp with
  | inl p => right; exact hq p
  | inr np => left; exact np
