-- lean_front/prelude/tautlin.lean
-- 0-Axiom Kernel-Checked `TautLin` Reflective Linear Integer Arithmetic Proof Engine.
-- Enables `omega` / `linarith` to synthesize genuine `lean_kernel`-verified proof terms
-- with ZERO `Taut.CertifiedOmega`, ZERO `Classical.choice`, ZERO `propext` (axioms = []).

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

theorem Int.ofNat_succ_eq (a : Nat) :
    Int.ofNat (Nat.succ a) = Int.add (Int.ofNat a) (Int.ofNat 1) := rfl

theorem Int.ofNat_add_eq (a b : Nat) :
    Int.ofNat (Nat.add a b) = Int.add (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.ofNat_hadd_eq (a b : Nat) :
    Int.ofNat (@HAdd.hAdd Nat Nat Nat instHAddNat a b) = Int.add (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.ofNat_mul_eq (a b : Nat) :
    Int.ofNat (Nat.mul a b) = Int.mul (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.ofNat_mul_eq_l (a b c : Nat) (h : a = c) :
    Int.ofNat (Nat.mul a b) = Int.mul (Int.ofNat c) (Int.ofNat b) := by
  rw [h]; rfl

theorem Int.ofNat_mul_eq_r (a b c : Nat) (h : b = c) :
    Int.ofNat (Nat.mul a b) = Int.mul (Int.ofNat a) (Int.ofNat c) := by
  rw [h]; rfl

theorem Int.ofNat_hmul_eq (a b : Nat) :
    Int.ofNat (a * b) = Int.mul (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.ofNat_hmul_eq_l (a b c : Nat) (h : a = c) :
    Int.ofNat (@HMul.hMul Nat Nat Nat instHMulNat a b) = Int.mul (Int.ofNat c) (Int.ofNat b) := by
  rw [h]; rfl

theorem Int.ofNat_hmul_eq_r (a b c : Nat) (h : b = c) :
    Int.ofNat (@HMul.hMul Nat Nat Nat instHMulNat a b) = Int.mul (Int.ofNat a) (Int.ofNat c) := by
  rw [h]; rfl

theorem Int.ofNat_le_of_nat_le {a b : Nat} (h : Nat.le a b) : Int.le (Int.ofNat a) (Int.ofNat b) := h

theorem Int.ofNat_lt_of_nat_lt {a b : Nat} (h : Nat.lt a b) : Int.lt (Int.ofNat a) (Int.ofNat b) := h

theorem TautLin.ofNat_inj {a b : Nat} (h : Int.ofNat a = Int.ofNat b) : a = b :=
  congrArg Int.posPart h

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

theorem Int.not_lt {a b : Int} : ¬ (a < b) ↔ b ≤ a := by
  constructor
  · intro h
    cases Int.le_or_gt b a with
    | inl hle => exact hle
    | inr hlt => exact False.elim (h hlt)
  · intro hle hlt
    exact Int.not_le_of_gt hlt hle

theorem Int.not_le {a b : Int} : ¬ (a ≤ b) ↔ b < a := by
  constructor
  · intro h
    cases Int.le_or_gt a b with
    | inl hle => exact False.elim (h hle)
    | inr hlt => exact hlt
  · intro hlt hle
    exact Int.not_le_of_gt hlt hle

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

theorem Int.sub_self (a : Int) : Int.sub a a = Int.ofNat 0 := Int.add_neg_cancel a

theorem Int.zero_emod (b : Int) : Int.mod (Int.ofNat 0) b = Int.ofNat 0 := by
  cases b with
  | ofNat k =>
    dsimp only [Int.mod, Int.div]
    rw [Nat.zero_div]; try rfl
  | negSucc k =>
    dsimp only [Int.mod, Int.div]
    rw [Nat.zero_div]; try rfl

theorem Int.emod_self {a : Int} : Int.mod a a = Int.ofNat 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact Int.zero_emod (Int.ofNat 0)
    | succ k =>
      dsimp only [Int.mod, Int.div]
      have h1 : Nat.div (Nat.succ k) (Nat.succ k) = 1 :=
        Eq.trans (Nat.congr (fun t => Nat.div t (Nat.succ k)) (Eq.symm (Nat.one_mul (Nat.succ k)))) (Nat.mul_div_cancel 1 (rfl : Nat.lt 0 (Nat.succ k)))
      rw [h1, Int.mul_one, Int.sub_self]
  | negSucc k =>
    dsimp only [Int.mod, Int.div]
    have h0 : Nat.div k (Nat.succ k) = 0 := by
      have hlt : Nat.lt (Nat.div k (Nat.succ k)) 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_one]; exact Nat.lt_succ_self k)
      exact Nat.le_antisymm (Nat.le_of_succ_le_succ hlt) (Nat.zero_le _)
    rw [h0]
    change Int.sub (Int.negSucc k) (Int.mul (Int.negSucc k) (Int.ofNat 1)) = Int.ofNat 0
    rw [Int.mul_one, Int.sub_self]

theorem Int.neg_emod_self (a : Int) : Int.mod (Int.neg a) a = Int.ofNat 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact Int.zero_emod (Int.ofNat 0)
    | succ k =>
      dsimp only [Int.mod, Int.neg, Int.div]
      have h0 : Nat.div k (Nat.succ k) = 0 := by
        have hlt : Nat.lt (Nat.div k (Nat.succ k)) 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_one]; exact Nat.lt_succ_self k)
        exact Nat.le_antisymm (Nat.le_of_succ_le_succ hlt) (Nat.zero_le _)
      rw [h0]
      change Int.sub (Int.neg (Int.ofNat (Nat.succ k))) (Int.mul (Int.ofNat (Nat.succ k)) (Int.neg (Int.ofNat 1))) = Int.ofNat 0
      rw [Int.mul_neg, Int.mul_one]
      dsimp only [Int.sub]
      rw [Int.neg_neg, Int.add_comm, Int.add_neg_cancel]
  | negSucc k =>
    dsimp only [Int.mod, Int.neg, Int.div]
    have h1 : Nat.div (Nat.succ k) (Nat.succ k) = 1 :=
      Eq.trans (Nat.congr (fun t => Nat.div t (Nat.succ k)) (Eq.symm (Nat.one_mul (Nat.succ k)))) (Nat.mul_div_cancel 1 (rfl : Nat.lt 0 (Nat.succ k)))
    rw [h1]
    change Int.sub (Int.ofNat (Nat.succ k)) (Int.mul (Int.neg (Int.ofNat (Nat.succ k))) (Int.neg (Int.ofNat 1))) = Int.ofNat 0
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_one, Int.sub_self]

theorem Int.ofNat_le {n m : Nat} : Int.le (Int.ofNat n) (Int.ofNat m) ↔ Nat.le n m :=
  Iff.refl (Nat.le n m)

theorem Int.sub_lt_sub_iff_right {a b c : Int} :
    Int.lt (Int.sub a c) (Int.sub b c) ↔ Int.lt a b := by
  constructor
  · intro h
    have s := Int.add_le_add h (Int.le_refl c)
    rw [Int.add_assoc, Int.add_comm (Int.ofNat 1) c, ← Int.add_assoc, Int.sub_add_cancel, Int.sub_add_cancel] at s
    exact s
  · intro h
    have s := Int.add_le_add h (Int.le_refl (Int.neg c))
    rw [Int.add_assoc, Int.add_comm (Int.ofNat 1) (Int.neg c), ← Int.add_assoc] at s
    exact s

theorem true_eq_decide_iff {p : Prop} [h : Decidable p] : (true = decide p) ↔ p := by
  cases h with
  | isFalse hnp => exact Iff.intro (fun ht => False.elim (Bool.true_ne_false ht)) (fun hp => False.elim (hnp hp))
  | isTrue hp => exact Iff.intro (fun _ => hp) (fun _ => rfl)

theorem false_eq_decide_iff {p : Prop} [h : Decidable p] : (false = decide p) ↔ ¬ p := by
  cases h with
  | isFalse hnp => exact Iff.intro (fun _ => hnp) (fun _ => rfl)
  | isTrue hp => exact Iff.intro (fun hf _ => Bool.false_ne_true hf) (fun hnp => False.elim (hnp hp))

theorem Bool.bne_true (a : Bool) : (a != true) = !a := by cases a <;> rfl
theorem Bool.bne_false (a : Bool) : (a != false) = a := by cases a <;> rfl
theorem Bool.true_bne (a : Bool) : (true != a) = !a := by cases a <;> rfl
theorem Bool.false_bne (a : Bool) : (false != a) = a := by cases a <;> rfl

theorem Int.ofNat_natAbs_of_nonneg (x : Int) (h : Int.le (Int.ofNat 0) x) :
    Int.ofNat (Int.natAbs x) = x := by
  cases x with
  | ofNat n => rfl
  | negSucc n => exfalso; exact Bool.false_ne_true h

theorem Int.ofNat_natAbs_of_neg (x : Int) (h : Int.lt x (Int.ofNat 0)) :
    Int.ofNat (Int.natAbs x) = Int.neg x := by
  cases x with
  | ofNat n => exfalso; exact Bool.false_ne_true h
  | negSucc n => rfl

-- =============================================================================
-- 0-Axiom Concrete `Nat`/`Int` Instances & Universal Derived Lemmas for `Lean.Grind`
-- =============================================================================

instance instGrindNatModuleNat : Lean.Grind.NatModule Nat :=
  Lean.Grind.NatModule.mk instAddNat instZeroNat Nat.add_zero Nat.zero_add Nat.add_assoc Nat.add_comm

instance instGrindSemiringNat : Lean.Grind.Semiring Nat :=
  Lean.Grind.Semiring.mk instGrindNatModuleNat instMulNat instOneNat instOfNatNat
    Nat.mul_assoc Nat.one_mul Nat.mul_one Nat.zero_mul Nat.mul_zero
    Nat.mul_add Nat.add_mul rfl rfl (fun _ => rfl)

instance instGrindCommSemiringNat : Lean.Grind.CommSemiring Nat :=
  Lean.Grind.CommSemiring.mk instGrindSemiringNat Nat.mul_comm

instance instGrindNatModuleInt : Lean.Grind.NatModule Int :=
  Lean.Grind.NatModule.mk instAddInt instZeroInt Int.add_zero Int.zero_add Int.add_assoc Int.add_comm

instance instGrindIntModuleInt : Lean.Grind.IntModule Int :=
  Lean.Grind.IntModule.mk instGrindNatModuleInt instSubInt instNegInt
    Int.sub_eq_add_neg Int.neg_add_cancel Int.add_neg_cancel

instance instGrindSemiringInt : Lean.Grind.Semiring Int :=
  Lean.Grind.Semiring.mk instGrindNatModuleInt instMulInt instOneInt instOfNatInt
    Int.mul_assoc Int.one_mul Int.mul_one Int.zero_mul Int.mul_zero
    Int.mul_add Int.add_mul rfl rfl (fun _ => rfl)

instance instGrindCommSemiringInt : Lean.Grind.CommSemiring Int :=
  Lean.Grind.CommSemiring.mk instGrindSemiringInt Int.mul_comm

instance instGrindRingInt : Lean.Grind.Ring Int :=
  Lean.Grind.Ring.mk instGrindSemiringInt instSubInt instNegInt
    Int.sub_eq_add_neg Int.neg_add_cancel Int.add_neg_cancel

instance instGrindCommRingInt : Lean.Grind.CommRing Int :=
  Lean.Grind.CommRing.mk instGrindRingInt Int.mul_comm

instance instGrindOrderedRingInt : Lean.Grind.OrderedRing Int :=
  Lean.Grind.OrderedRing.mk
    (fun a b c h => Int.add_le_add_right h c)
    (fun a b ha hb => Int.mul_nonneg ha hb)
    (by decide)

theorem Lean.Grind.NatModule.add_left_comm {α : Type u} [Lean.Grind.NatModule α] (a b c : α) :
    Add.add a (Add.add b c) = Add.add b (Add.add a c) := by
  rw [← Lean.Grind.NatModule.add_assoc, Lean.Grind.NatModule.add_comm a b, Lean.Grind.NatModule.add_assoc]

theorem Lean.Grind.CommSemiring.mul_left_comm {α : Type u} [Lean.Grind.CommSemiring α] (a b c : α) :
    Mul.mul a (Mul.mul b c) = Mul.mul b (Mul.mul a c) := by
  rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm a b, Lean.Grind.Semiring.mul_assoc]

theorem Lean.Grind.Semiring.ne_zero_of_mul_ne_zero_left {α : Type u} [Lean.Grind.Semiring α]
    {a b : α} (h : Mul.mul a b ≠ Zero.zero) : a ≠ Zero.zero := by
  intro ha
  rw [ha, Lean.Grind.Semiring.zero_mul] at h
  exact h rfl

theorem Lean.Grind.Semiring.ne_zero_of_mul_ne_zero_right {α : Type u} [Lean.Grind.Semiring α]
    {a b : α} (h : Mul.mul a b ≠ Zero.zero) : b ≠ Zero.zero := by
  intro hb
  rw [hb, Lean.Grind.Semiring.mul_zero] at h
  exact h rfl

theorem Lean.Grind.IntModule.add_left_cancel {α : Type u} [Lean.Grind.IntModule α]
    {a b c : α} (h : Add.add a b = Add.add a c) : b = c := by
  have h1 : Add.add (Neg.neg a) (Add.add a b) = Add.add (Neg.neg a) (Add.add a c) :=
    congrArg (fun x => Add.add (Neg.neg a) x) h
  have ha1 := Lean.Grind.NatModule.add_assoc (Neg.neg a) a b
  have ha2 := Lean.Grind.NatModule.add_assoc (Neg.neg a) a c
  have hc := Lean.Grind.IntModule.neg_add_cancel a
  have hz1 := Lean.Grind.NatModule.zero_add b
  have hz2 := Lean.Grind.NatModule.zero_add c
  rw [← ha1, ← ha2, hc, hz1, hz2] at h1
  exact h1

theorem Lean.Grind.IntModule.add_right_cancel {α : Type u} [Lean.Grind.IntModule α]
    {a b c : α} (h : Add.add a c = Add.add b c) : a = b := by
  have hc1 := Lean.Grind.NatModule.add_comm a c
  have hc2 := Lean.Grind.NatModule.add_comm b c
  rw [hc1, hc2] at h
  exact Lean.Grind.IntModule.add_left_cancel h

theorem Lean.Grind.IntModule.neg_zero {α : Type u} [Lean.Grind.IntModule α] :
    Neg.neg (Zero.zero : α) = Zero.zero := by
  apply Lean.Grind.IntModule.add_left_cancel (a := (Zero.zero : α))
  have h1 := Lean.Grind.IntModule.add_neg_cancel (Zero.zero : α)
  have h2 := Lean.Grind.NatModule.add_zero (Zero.zero : α)
  rw [h1, h2]

theorem Lean.Grind.IntModule.neg_neg {α : Type u} [Lean.Grind.IntModule α] (a : α) :
    Neg.neg (Neg.neg a) = a := by
  apply Lean.Grind.IntModule.add_left_cancel (a := Neg.neg a)
  have h1 := Lean.Grind.IntModule.add_neg_cancel (Neg.neg a)
  have h2 := Lean.Grind.IntModule.neg_add_cancel a
  rw [h1, h2]

theorem Lean.Grind.IntModule.neg_add {α : Type u} [Lean.Grind.IntModule α] (a b : α) :
    Neg.neg (Add.add a b) = Add.add (Neg.neg a) (Neg.neg b) := by
  apply Lean.Grind.IntModule.add_left_cancel (a := Add.add a b)
  have h1 := Lean.Grind.IntModule.add_neg_cancel (Add.add a b)
  have h2 := Lean.Grind.NatModule.add_assoc a b (Add.add (Neg.neg a) (Neg.neg b))
  have h3 := Lean.Grind.NatModule.add_assoc b (Neg.neg a) (Neg.neg b)
  have h4 := Lean.Grind.NatModule.add_comm b (Neg.neg a)
  have h5 := Lean.Grind.NatModule.add_assoc (Neg.neg a) b (Neg.neg b)
  have h6 := Lean.Grind.IntModule.add_neg_cancel b
  have h7 := Lean.Grind.NatModule.add_zero (Neg.neg a)
  have h8 := Lean.Grind.IntModule.add_neg_cancel a
  rw [h1, h2, ← h3, h4, h5, h6, h7, h8]

theorem Lean.Grind.IntModule.sub_self {α : Type u} [Lean.Grind.IntModule α] (a : α) :
    Sub.sub a a = Zero.zero := by
  have h1 := Lean.Grind.IntModule.sub_eq_add_neg a a
  have h2 := Lean.Grind.IntModule.add_neg_cancel a
  rw [h1, h2]

theorem Lean.Grind.IntModule.sub_zero {α : Type u} [Lean.Grind.IntModule α] (a : α) :
    Sub.sub a Zero.zero = a := by
  have h1 := Lean.Grind.IntModule.sub_eq_add_neg a (Zero.zero : α)
  have h2 : Neg.neg (Zero.zero : α) = Zero.zero := Lean.Grind.IntModule.neg_zero
  have h3 := Lean.Grind.NatModule.add_zero a
  rw [h1, h2, h3]

theorem Lean.Grind.IntModule.zero_sub {α : Type u} [Lean.Grind.IntModule α] (a : α) :
    Sub.sub Zero.zero a = Neg.neg a := by
  have h1 := Lean.Grind.IntModule.sub_eq_add_neg (Zero.zero : α) a
  have h2 := Lean.Grind.NatModule.zero_add (Neg.neg a)
  rw [h1, h2]

theorem Lean.Grind.IntModule.eq_of_sub_eq_zero {α : Type u} [Lean.Grind.IntModule α]
    {a b : α} (h : Sub.sub a b = Zero.zero) : a = b := by
  have hs := Lean.Grind.IntModule.sub_eq_add_neg a b
  rw [hs] at h
  have h1 : Add.add (Add.add a (Neg.neg b)) b = Add.add Zero.zero b := congrArg (fun x => Add.add x b) h
  have h2 := Lean.Grind.NatModule.add_assoc a (Neg.neg b) b
  have h3 := Lean.Grind.IntModule.neg_add_cancel b
  have h4 := Lean.Grind.NatModule.add_zero a
  have h5 := Lean.Grind.NatModule.zero_add b
  rw [h2, h3, h4, h5] at h1
  exact h1

theorem Lean.Grind.IntModule.sub_ne_zero_of_ne {α : Type u} [Lean.Grind.IntModule α]
    {a b : α} (h : a ≠ b) : Sub.sub a b ≠ Zero.zero :=
  fun h0 => h (Lean.Grind.IntModule.eq_of_sub_eq_zero h0)

theorem Lean.Grind.Ring.mul_neg {α : Type u} [Lean.Grind.Ring α] (a b : α) :
    Mul.mul a (Neg.neg b) = Neg.neg (Mul.mul a b) := by
  apply Lean.Grind.IntModule.add_left_cancel (a := Mul.mul a b)
  have h1 := Lean.Grind.Semiring.left_distrib a b (Neg.neg b)
  have h2 := Lean.Grind.IntModule.add_neg_cancel b
  have h3 := Lean.Grind.Semiring.mul_zero a
  have h4 := Lean.Grind.IntModule.add_neg_cancel (Mul.mul a b)
  rw [← h1, h2, h3, h4]

theorem Lean.Grind.Ring.neg_mul {α : Type u} [Lean.Grind.Ring α] (a b : α) :
    Mul.mul (Neg.neg a) b = Neg.neg (Mul.mul a b) := by
  apply Lean.Grind.IntModule.add_left_cancel (a := Mul.mul a b)
  have h1 := Lean.Grind.Semiring.right_distrib a (Neg.neg a) b
  have h2 := Lean.Grind.IntModule.add_neg_cancel a
  have h3 := Lean.Grind.Semiring.zero_mul b
  have h4 := Lean.Grind.IntModule.add_neg_cancel (Mul.mul a b)
  rw [← h1, h2, h3, h4]

theorem Lean.Grind.Ring.mul_sub {α : Type u} [Lean.Grind.Ring α] (a b c : α) :
    Mul.mul a (Sub.sub b c) = Sub.sub (Mul.mul a b) (Mul.mul a c) := by
  have h1 := Lean.Grind.IntModule.sub_eq_add_neg b c
  have h2 := Lean.Grind.IntModule.sub_eq_add_neg (Mul.mul a b) (Mul.mul a c)
  have h3 := Lean.Grind.Semiring.left_distrib a b (Neg.neg c)
  have h4 := Lean.Grind.Ring.mul_neg a c
  rw [h1, h2, h3, h4]

theorem Lean.Grind.Ring.sub_mul {α : Type u} [Lean.Grind.Ring α] (a b c : α) :
    Mul.mul (Sub.sub a b) c = Sub.sub (Mul.mul a c) (Mul.mul b c) := by
  have h1 := Lean.Grind.IntModule.sub_eq_add_neg a b
  have h2 := Lean.Grind.IntModule.sub_eq_add_neg (Mul.mul a c) (Mul.mul b c)
  have h3 := Lean.Grind.Semiring.right_distrib a (Neg.neg b) c
  have h4 := Lean.Grind.Ring.neg_mul b c
  rw [h1, h2, h3, h4]

theorem Lean.Grind.Field.div_self {α : Type u} [Lean.Grind.Field α]
    {a : α} (h : a ≠ Zero.zero) : Mul.mul a (Inv.inv a) = One.one :=
  Lean.Grind.Field.mul_inv_cancel a h

theorem Lean.Grind.Field.inv_mul_cancel {α : Type u} [Lean.Grind.Field α]
    (a : α) (h : a ≠ Zero.zero) : Mul.mul (Inv.inv a) a = One.one := by
  rw [Lean.Grind.CommSemiring.mul_comm, Lean.Grind.Field.mul_inv_cancel a h]

theorem Lean.Grind.Field.div_zero {α : Type u} [Lean.Grind.Field α] (a : α) :
    Mul.mul a (Inv.inv Zero.zero) = Zero.zero := by
  have hz : Inv.inv (Zero.zero : α) = Zero.zero := Lean.Grind.Field.inv_zero
  rw [hz, Lean.Grind.Semiring.mul_zero]

theorem Lean.Grind.Field.zero_div {α : Type u} [Lean.Grind.Field α] (a : α) :
    Mul.mul Zero.zero (Inv.inv a) = Zero.zero :=
  Lean.Grind.Semiring.zero_mul (Inv.inv a)

theorem Lean.Grind.IntModule.add_neg_cancel_left {α : Type u} [Lean.Grind.IntModule α] (a b : α) :
    Add.add a (Add.add (Neg.neg a) b) = b := by
  have h1 := Lean.Grind.NatModule.add_assoc a (Neg.neg a) b
  have h2 := Lean.Grind.IntModule.add_neg_cancel a
  have h3 := Lean.Grind.NatModule.zero_add b
  rw [← h1, h2, h3]

theorem Lean.Grind.IntModule.neg_add_cancel_left {α : Type u} [Lean.Grind.IntModule α] (a b : α) :
    Add.add (Neg.neg a) (Add.add a b) = b := by
  have h1 := Lean.Grind.NatModule.add_assoc (Neg.neg a) a b
  have h2 := Lean.Grind.IntModule.neg_add_cancel a
  have h3 := Lean.Grind.NatModule.zero_add b
  rw [← h1, h2, h3]

theorem Lean.Grind.Semiring.ofNat_two {α : Type u} [inst : Lean.Grind.Semiring α] :
    @OfNat.ofNat α 2 (@Lean.Grind.Semiring.toOfNat α inst 2) = Add.add One.one One.one := by
  have h1 := @Lean.Grind.Semiring.ofNat_succ α inst 1
  have h2 := @Lean.Grind.Semiring.ofNat_one α inst
  rw [h1, h2]

theorem Lean.Grind.Semiring.ofNat_three {α : Type u} [inst : Lean.Grind.Semiring α] :
    @OfNat.ofNat α 3 (@Lean.Grind.Semiring.toOfNat α inst 3) = Add.add (Add.add One.one One.one) One.one := by
  have h1 := @Lean.Grind.Semiring.ofNat_succ α inst 2
  have h2 := @Lean.Grind.Semiring.ofNat_two α inst
  rw [h1, h2]

theorem Lean.Grind.Semiring.ofNat_four {α : Type u} [inst : Lean.Grind.Semiring α] :
    @OfNat.ofNat α 4 (@Lean.Grind.Semiring.toOfNat α inst 4) = Add.add (Add.add (Add.add One.one One.one) One.one) One.one := by
  have h1 := @Lean.Grind.Semiring.ofNat_succ α inst 3
  have h2 := @Lean.Grind.Semiring.ofNat_three α inst
  rw [h1, h2]

theorem Lean.Grind.Semiring.ofNat_five {α : Type u} [inst : Lean.Grind.Semiring α] :
    @OfNat.ofNat α 5 (@Lean.Grind.Semiring.toOfNat α inst 5) = Add.add (Add.add (Add.add (Add.add One.one One.one) One.one) One.one) One.one := by
  have h1 := @Lean.Grind.Semiring.ofNat_succ α inst 4
  have h2 := @Lean.Grind.Semiring.ofNat_four α inst
  rw [h1, h2]

theorem Int.ediv_neg (a b : Int) : Int.div a (Int.neg b) = Int.neg (Int.div a b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        change Int.ofNat (Nat.div m 0) = Int.neg (Int.ofNat (Nat.div m 0))
        rw [Nat.div_zero m]
        rfl
      | succ k => rfl
    | negSucc k =>
      change Int.ofNat (Nat.div m (Nat.succ k)) = Int.neg (Int.neg (Int.ofNat (Nat.div m (Nat.succ k))))
      have hnn := Int.neg_neg (Int.ofNat (Nat.div m (Nat.succ k)))
      rw [hnn]
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        change Int.ofNat (Nat.succ (Nat.div m (Nat.succ k))) = Int.neg (Int.negSucc (Nat.div m (Nat.succ k)))
        rfl
    | negSucc k =>
      change Int.negSucc (Nat.div m (Nat.succ k)) = Int.neg (Int.ofNat (Nat.succ (Nat.div m (Nat.succ k))))
      rfl

theorem Int.ediv_one (a : Int) : Int.div a (Int.ofNat 1) = a := by omega
theorem Int.ediv_neg_one (a : Int) : Int.div a (Int.neg (Int.ofNat 1)) = Int.neg a := by
  cases a with
  | ofNat n =>
    have hd : Nat.div n 1 = n := by omega
    change Int.neg (Int.ofNat (Nat.div n 1)) = Int.neg (Int.ofNat n)
    rw [hd]
  | negSucc n =>
    have hd : Nat.div n 1 = n := by omega
    change Int.ofNat (Nat.succ (Nat.div n 1)) = Int.ofNat (Nat.succ n)
    rw [hd]

theorem List.sizeOf_lt_of_mem {α : Type u} [SizeOf α] {a : α} {l : List α} (h : List.mem a l) :
    Nat.lt (sizeOf a) (sizeOf l) := by
  induction l with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases h with
    | inl heq =>
      rw [heq]
      change Nat.lt (sizeOf hd) (Nat.add (Nat.add 1 (sizeOf hd)) (sizeOf tl))
      omega
    | inr htl =>
      have h1 := ih htl
      change Nat.lt (sizeOf a) (Nat.add (Nat.add 1 (sizeOf hd)) (sizeOf tl))
      omega

def List.noConfusionType.{v, u} {α : Type u} (P : Sort v) (x y : List α) : Sort v :=
  List.rec (motive := fun _ => Sort v)
    (List.rec (motive := fun _ => Sort v) (P → P) (fun _ _ _ => P) y)
    (fun h1 t1 _ => List.rec (motive := fun _ => Sort v) P (fun h2 t2 _ => (h1 = h2 → t1 = t2 → P) → P) y) x

def List.noConfusion.{v, u} {α : Type u} {P : Sort v} {x y : List α} (h : x = y) :
    List.noConfusionType P x y :=
  @Eq.rec (List α) x (fun y _ => List.noConfusionType P x y)
    (@List.rec α (fun z => List.noConfusionType P z z)
      (fun p => p) (fun _ _ _ k => k rfl rfl) x) y h

def Option.noConfusionType.{v, u} {α : Type u} (P : Sort v) (x y : Option α) : Sort v :=
  Option.rec (motive := fun _ => Sort v)
    (Option.rec (motive := fun _ => Sort v) (P → P) (fun _ => P) y)
    (fun a => Option.rec (motive := fun _ => Sort v) P (fun b => (a = b → P) → P) y) x

def Option.noConfusion.{v, u} {α : Type u} {P : Sort v} {x y : Option α} (h : x = y) :
    Option.noConfusionType P x y :=
  @Eq.rec (Option α) x (fun y _ => Option.noConfusionType P x y)
    (@Option.rec α (fun z => Option.noConfusionType P z z)
      (fun p => p) (fun _ k => k rfl) x) y h

theorem Nat.zero_lt_of_lt {a b : Nat} (h : Nat.lt a b) : Nat.lt 0 b := by omega
theorem Nat.zero_lt_of_ne_zero {a : Nat} (h : a ≠ 0) : Nat.lt 0 a := by omega
theorem Nat.sub_succ_lt_self (a i : Nat) (h : Nat.lt i a) : Nat.lt (Nat.sub a (Nat.succ i)) a := by omega

theorem Lean.Grind.Semiring.natCast_zero {α : Type u} [inst : Lean.Grind.Semiring α] :
    @NatCast.natCast α (@instNatCastOfSemiring α inst) 0 = Zero.zero :=
  @Lean.Grind.Semiring.ofNat_zero α inst

theorem Lean.Grind.Semiring.natCast_one {α : Type u} [inst : Lean.Grind.Semiring α] :
    @NatCast.natCast α (@instNatCastOfSemiring α inst) 1 = One.one :=
  @Lean.Grind.Semiring.ofNat_one α inst

theorem Lean.Grind.Ring.intCast_zero {α : Type u} [inst : Lean.Grind.Ring α] :
    @IntCast.intCast α (@instIntCastOfRing α inst) (Int.ofNat 0) = Zero.zero :=
  @Lean.Grind.Semiring.ofNat_zero α (@Lean.Grind.Ring.toSemiring α inst)

theorem Lean.Grind.Ring.intCast_one {α : Type u} [inst : Lean.Grind.Ring α] :
    @IntCast.intCast α (@instIntCastOfRing α inst) (Int.ofNat 1) = One.one :=
  @Lean.Grind.Semiring.ofNat_one α (@Lean.Grind.Ring.toSemiring α inst)

theorem Lean.Grind.Ring.intCast_negSucc {α : Type u} [inst : Lean.Grind.Ring α] (n : Nat) :
    @IntCast.intCast α (@instIntCastOfRing α inst) (Int.negSucc n) =
      @Neg.neg α (@Lean.Grind.Ring.toNeg α inst)
        (@OfNat.ofNat α (Nat.succ n) (@Lean.Grind.Ring.toOfNat α inst (Nat.succ n))) :=
  rfl

theorem Lean.Grind.Semiring.pow_succ {α : Type u} [inst : Lean.Grind.Semiring α] (a : α) (n : Nat) :
    a ^ (Nat.succ n) = Mul.mul (a ^ n) a :=
  rfl

theorem Lean.Grind.Field.div_eq_mul_inv {α : Type u} [inst : Lean.Grind.Field α] (a b : α) :
    a / b = Mul.mul a (Inv.inv b) :=
  rfl

theorem Lean.Grind.Field.mul_inv_cancel_right {α : Type u} [inst : Lean.Grind.Field α] (b a : α) (h : a ≠ Zero.zero) :
    Mul.mul (Mul.mul b a) (Inv.inv a) = b := by
  rw [Lean.Grind.Semiring.mul_assoc]
  rw [Lean.Grind.Field.mul_inv_cancel a h]
  rw [Lean.Grind.Semiring.mul_one]

theorem Lean.Grind.Field.mul_inv_cancel_left {α : Type u} [inst : Lean.Grind.Field α] (a c : α) (h : a ≠ Zero.zero) :
    Mul.mul a (Mul.mul (Inv.inv a) c) = c := by
  rw [← Lean.Grind.Semiring.mul_assoc]
  rw [Lean.Grind.Field.mul_inv_cancel a h]
  rw [Lean.Grind.Semiring.one_mul]

theorem Lean.Grind.Field.inv_mul_cancel_right {α : Type u} [inst : Lean.Grind.Field α] (b a : α) (h : a ≠ Zero.zero) :
    Mul.mul (Mul.mul b (Inv.inv a)) a = b := by
  rw [Lean.Grind.Semiring.mul_assoc]
  rw [Lean.Grind.Field.inv_mul_cancel a h]
  rw [Lean.Grind.Semiring.mul_one]

theorem Lean.Grind.Field.neg_inv_mul_cancel_right {α : Type u} [inst : Lean.Grind.Field α] (b a : α) (h : a ≠ Zero.zero) :
    Mul.mul (Mul.mul b (Inv.inv (Neg.neg a))) a = Neg.neg b := by
  have hneg : Neg.neg a ≠ Zero.zero := by
    intro h0
    apply h
    rw [← Lean.Grind.IntModule.neg_neg a, h0, Lean.Grind.IntModule.neg_zero]
  have h1 : Mul.mul (Mul.mul b (Inv.inv (Neg.neg a))) (Neg.neg a) = b :=
    Lean.Grind.Field.inv_mul_cancel_right b (Neg.neg a) hneg
  rw [Lean.Grind.Ring.mul_neg] at h1
  have h2 := congrArg Neg.neg h1
  rw [Lean.Grind.IntModule.neg_neg] at h2
  exact h2

theorem List.sum_append (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    omega

theorem List.sum_singleton (a : Nat) : [a].sum = a := by
  simp

theorem List.drop_append_of_le_length {α : Type u} {l1 l2 : List α} {i : Nat} (h : i ≤ l1.length) :
    List.drop i (l1 ++ l2) = List.drop i l1 ++ l2 := by
  revert i
  induction l1 with
  | nil =>
    intro i h
    have hi : i = 0 := by
      simp at h
      omega
    rw [hi]
    rfl
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k ≤ xs.length := by
        simp at h
        omega
      exact ih hk

theorem List.length_take_le {α : Type u} (n : Nat) (l : List α) : (List.take n l).length ≤ l.length := by
  revert n
  induction l with
  | nil => intro n; cases n <;> simp
  | cons x xs ih =>
    intro n
    cases n with
    | zero => simp
    | succ k =>
      have hk := ih k
      simp
      omega

theorem List.getElem_take {α : Type u} {xs : List α} {n i : Nat} (h : i < (List.take n xs).length) :
    (List.take n xs)[i]'h = xs[i]'(Nat.lt_of_lt_of_le h (List.length_take_le n xs)) := by
  revert n i
  induction xs with
  | nil =>
    intro n i h
    cases n with
    | zero => exfalso; exact Nat.not_lt_zero i h
    | succ k => exfalso; exact Nat.not_lt_zero i h
  | cons a tl ih =>
    intro n i h
    cases n with
    | zero => exfalso; exact Nat.not_lt_zero i h
    | succ k =>
      cases i with
      | zero => rfl
      | succ j => exact ih (Nat.le_of_succ_le_succ h)

theorem Array.size_pop_le {α : Type u} (xs : Array α) : xs.pop.size ≤ xs.size :=
  List.length_take_le (xs.size - 1) xs.toList

theorem Array.getElem_pop {α : Type u} {xs : Array α} {i : Nat} (h : i < xs.pop.size) :
    xs.pop[i]'h = xs[i]'(Nat.lt_of_lt_of_le h (Array.size_pop_le xs)) :=
  List.getElem_take h

theorem Int.lt_irrefl (a : Int) : ¬ (a < a) :=
  Int.not_lt_self a

theorem Int.lt_trans {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c := by
  omega

-- =========================================================================
-- L3-6 0-Axiom Standard Order, Lex, Grind Algebra, List & Array Theorems
-- =========================================================================

namespace Prod
inductive Lex {α : Type u} {β : Type v} (ra : α → α → Prop) (rb : β → β → Prop) : Prod α β → Prod α β → Prop
  | left {a₁ : α} (b₁ : β) {a₂ : α} (b₂ : β) (h : ra a₁ a₂) : Lex ra rb (a₁, b₁) (a₂, b₂)
  | right (a : α) {b₁ b₂ : β} (h : rb b₁ b₂) : Lex ra rb (a, b₁) (a, b₂)
end Prod

theorem Prod.lex_def {α : Type u} {β : Type v} {ra : α → α → Prop} {rb : β → β → Prop} {p q : Prod α β} :
    Prod.Lex ra rb p q ↔ ra p.1 q.1 ∨ (p.1 = q.1 ∧ rb p.2 q.2) := by
  constructor
  · intro h
    cases h with
    | left _ _ hra => exact Or.inl hra
    | right _ hrb => exact Or.inr ⟨rfl, hrb⟩
  · intro h
    cases p with
    | mk a₁ b₁ =>
      cases q with
      | mk a₂ b₂ =>
        cases h with
        | inl hra => exact Prod.Lex.left b₁ b₂ hra
        | inr hrb =>
          cases hrb with
          | intro heq hb =>
            cases heq
            exact Prod.Lex.right a₁ hb

class Std.ReflCmp {α : Type u} (cmp : α → α → Ordering) : Prop where
  compare_self : ∀ {a : α}, cmp a a = Ordering.eq

class Std.OrientedCmp {α : Type u} (cmp : α → α → Ordering) : Prop where
  eq_swap : ∀ {a b : α}, cmp a b = (cmp b a).swap

class Std.TransCmp {α : Type u} (cmp : α → α → Ordering) extends Std.OrientedCmp cmp : Prop where
  isLE_trans : ∀ {a b c : α}, cmp a b ≠ Ordering.gt → cmp b c ≠ Ordering.gt → cmp a c ≠ Ordering.gt

class Std.LawfulEqCmp {α : Type u} (cmp : α → α → Ordering) extends Std.ReflCmp cmp : Prop where
  eq_of_compare : ∀ {a b : α}, cmp a b = Ordering.eq → a = b

class Lean.Grind.OrderedAdd (α : Type u) [LE α] [Add α] : Prop where
  add_le_left_iff : ∀ {a b : α} (c : α), a + c ≤ b + c ↔ a ≤ b

theorem Lean.Grind.Semiring.pow_zero {α : Type u} [inst : Lean.Grind.Semiring α] (a : α) :
    a ^ 0 = One.one := rfl

theorem Lean.Grind.Semiring.pow_one {α : Type u} [inst : Lean.Grind.Semiring α] (a : α) :
    a ^ 1 = a := by
  rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul]

theorem Lean.Grind.Semiring.natCast_succ {α : Type u} [inst : Lean.Grind.Semiring α] (n : Nat) :
    @NatCast.natCast α (@instNatCastOfSemiring α inst) (Nat.succ n) =
      Add.add (@NatCast.natCast α (@instNatCastOfSemiring α inst) n) One.one :=
  @Lean.Grind.Semiring.ofNat_succ α inst n

theorem Lean.Grind.Ring.intCast_ofNat {α : Type u} [inst : Lean.Grind.Ring α] (n : Nat) :
    @IntCast.intCast α (@instIntCastOfRing α inst) (Int.ofNat n) =
      @OfNat.ofNat α n (@Lean.Grind.Ring.toOfNat α inst n) := rfl

theorem Lean.Grind.NatModule.nsmul_zero {α : Type u} [inst : Lean.Grind.NatModule α] (n : Nat) :
    @HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) n Zero.zero = Zero.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Add.add (@HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) k Zero.zero) Zero.zero = Zero.zero
    rw [ih, Lean.Grind.NatModule.add_zero]

instance Lean.Grind.instNatModuleNat : Lean.Grind.NatModule Nat where
  toAdd := instAddNat
  toZero := ⟨0⟩
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm

instance Lean.Grind.instSemiringNat : Lean.Grind.Semiring Nat where
  toNatModule := Lean.Grind.instNatModuleNat
  toMul := instMulNat
  toOne := ⟨1⟩
  toOfNat := fun n => ⟨n⟩
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul
  ofNat_zero := rfl
  ofNat_one := rfl
  ofNat_succ := fun _ => rfl

instance Lean.Grind.instCommSemiringNat : Lean.Grind.CommSemiring Nat where
  toSemiring := Lean.Grind.instSemiringNat
  mul_comm := Nat.mul_comm

instance Lean.Grind.instNatModuleInt : Lean.Grind.NatModule Int where
  toAdd := instAddInt
  toZero := ⟨Int.ofNat 0⟩
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm

instance Lean.Grind.instIntModuleInt : Lean.Grind.IntModule Int where
  toNatModule := Lean.Grind.instNatModuleInt
  toNeg := instNegInt
  toSub := instSubInt
  sub_eq_add_neg := fun _ _ => rfl
  neg_add_cancel := Int.neg_add_cancel
  add_neg_cancel := Int.add_neg_cancel

instance Lean.Grind.instSemiringInt : Lean.Grind.Semiring Int where
  toNatModule := Lean.Grind.instNatModuleInt
  toMul := instMulInt
  toOne := ⟨Int.ofNat 1⟩
  toOfNat := fun n => ⟨Int.ofNat n⟩
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  ofNat_zero := rfl
  ofNat_one := rfl
  ofNat_succ := fun _ => rfl

instance Lean.Grind.instRingInt : Lean.Grind.Ring Int where
  toSemiring := Lean.Grind.instSemiringInt
  toSub := instSubInt
  toNeg := instNegInt
  sub_eq_add_neg := fun _ _ => rfl
  neg_add_cancel := Int.neg_add_cancel
  add_neg_cancel := Int.add_neg_cancel

instance Lean.Grind.instCommRingInt : Lean.Grind.CommRing Int where
  toRing := Lean.Grind.instRingInt
  mul_comm := Int.mul_comm

instance Lean.Grind.instOrderedRingInt : Lean.Grind.OrderedRing Int where
  add_le_left := fun a b c h => Int.add_le_add_right h c
  mul_nonneg := fun a b ha hb => Int.mul_nonneg ha hb
  zero_lt_one := by decide

theorem Int.natCast_add (a b : Nat) : Int.ofNat (Nat.add a b) = Int.add (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.natCast_pow (a n : Nat) : Int.ofNat (Nat.pow a n) = Int.pow (Int.ofNat a) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Int.ofNat (Nat.mul (Nat.pow a k) a) = Int.mul (Int.pow (Int.ofNat a) k) (Int.ofNat a)
    rw [Int.natCast_mul, ih]

theorem Int.natCast_shiftLeft (a s : Nat) : Int.ofNat (Nat.shl a s) = Int.shiftLeft (Int.ofNat a) s := by
  dsimp only [Int.shiftLeft]
  revert a
  induction s with
  | zero =>
    intro a
    change Int.ofNat a = Int.mul (Int.ofNat a) (Int.ofNat 1)
    rw [Int.mul_one]
  | succ k ih =>
    intro a
    change Int.ofNat (Nat.shl (Nat.mul 2 a) k) = Int.mul (Int.ofNat a) (Int.ofNat (Nat.mul (Nat.pow 2 k) 2))
    rw [ih (Nat.mul 2 a), Int.natCast_mul, Int.natCast_mul]
    rw [Int.mul_comm (Int.ofNat 2) (Int.ofNat a), Int.mul_assoc, Int.mul_comm (Int.ofNat 2) (Int.ofNat (Nat.pow 2 k))]

theorem Int.natCast_inj {a b : Nat} : Int.ofNat a = Int.ofNat b ↔ a = b := by
  constructor
  · intro h; injection h
  · intro h; rw [h]

theorem List.getElem?_cons {α : Type u} {a : α} {l : List α} {i : Nat} :
    List.getElem? (List.cons a l) i = match i with | 0 => Option.some a | Nat.succ k => List.getElem? l k := by
  cases i <;> rfl

theorem List.getElem_cons {α : Type u} {a : α} {l : List α} {i : Nat} (h : Nat.lt i (List.cons a l).length) :
    (List.cons a l)[i]'h = match i, h with | 0, _ => a | Nat.succ k, hk => l[k]'(Nat.le_of_succ_le_succ hk) := by
  cases i <;> rfl

theorem List.drop_length {α : Type u} (l : List α) : List.drop l.length l = List.nil := by
  induction l with
  | nil => rfl
  | cons _ tl ih => exact ih

theorem List.eq_nil_of_length_eq_zero {α : Type u} {l : List α} (h : l.length = 0) : l = List.nil := by
  cases l with
  | nil => rfl
  | cons _ tl => exfalso; exact Nat.succ_ne_zero tl.length h

theorem TautLin.list_take_eq_self_iff {α : Type u} (l : List α) {n : Nat} : List.take n l = l ↔ l.length ≤ n := by
  revert n
  induction l with
  | nil =>
    intro n
    constructor
    · intro _; exact Nat.zero_le n
    · intro _; cases n <;> rfl
  | cons a tl ih =>
    intro n
    cases n with
    | zero =>
      constructor
      · intro h; exfalso; exact Nat.succ_ne_zero tl.length (Eq.symm (congrArg List.length h))
      · intro h; exfalso; exact Bool.false_ne_true h
    | succ k =>
      constructor
      · intro h
        have htl : List.take k tl = tl := (List.cons.inj h).2
        exact Nat.succ_le_succ ((ih (n := k)).mp htl)
      · intro h
        have htl := (ih (n := k)).mpr (Nat.le_of_succ_le_succ h)
        exact congrArg (List.cons a) htl

theorem List.length_reverseAux {α : Type u} (as bs : List α) :
    (List.reverseAux as bs).length = as.length + bs.length := by
  revert bs
  induction as with
  | nil => intro bs; dsimp only [List.reverseAux, List.length]; omega
  | cons a tl ih =>
    intro bs
    dsimp only [List.reverseAux, List.length]
    rw [ih (List.cons a bs)]
    dsimp only [List.length]
    omega

theorem List.length_reverse {α : Type u} (as : List α) : as.reverse.length = as.length := by
  dsimp only [List.reverse]
  rw [List.length_reverseAux]
  dsimp only [List.length]
  omega

theorem List.reverseAux_eq_append {α : Type u} (as bs : List α) :
    List.reverseAux as bs = List.append (List.reverse as) bs := by
  revert bs
  induction as with
  | nil => intro bs; rfl
  | cons a tl ih =>
    intro bs
    change List.reverseAux tl (List.cons a bs) = List.append (List.reverseAux tl [a]) bs
    rw [ih (List.cons a bs), ih [a]]
    exact Eq.symm (List.append_assoc tl.reverse [a] bs)

theorem List.reverse_cons {α : Type u} (a : α) (as : List α) :
    (List.cons a as).reverse = List.append as.reverse [a] :=
  List.reverseAux_eq_append as [a]

theorem List.getElem_congr_list {α : Type u} {l₁ l₂ : List α} (hl : l₁ = l₂) {i : Nat} (h : Nat.lt i l₁.length) :
    l₁[i]'h = l₂[i]'(by rw [← hl]; exact h) := by
  cases hl
  rfl

theorem List.getElem_reverse {α : Type u} {l : List α} {i : Nat} (h : Nat.lt i l.reverse.length) :
    l.reverse[i]'h = l[Nat.sub (Nat.sub l.length 1) i]'(by rw [List.length_reverse] at h; omega) := by
  revert i
  induction l with
  | nil => intro i h; exfalso; exact Bool.false_ne_true h
  | cons a tl ih =>
    intro i h
    have hrev : (List.cons a tl).reverse = List.append tl.reverse [a] := List.reverse_cons a tl
    have hlen : (List.cons a tl).reverse.length = Nat.succ tl.length := by rw [List.length_reverse]; rfl
    have hi_le : Nat.le i tl.length := by rw [hlen] at h; omega
    by_cases hlt : Nat.lt i tl.length
    · have hlt_rev : Nat.lt i tl.reverse.length := by rw [List.length_reverse]; exact hlt
      have h1 := List.getElem_congr_list hrev h
      rw [h1, List.getElem_append_left hlt_rev, ih hlt_rev]
      have hidx : Nat.sub (Nat.sub (List.cons a tl).length 1) i = Nat.succ (Nat.sub (Nat.sub tl.length 1) i) := by
        dsimp only [List.length]; omega
      exact Eq.symm (List.getElem_congr_idx hidx (by rw [List.length_reverse] at h; omega))
    · have heq : i = tl.length := by omega
      have hge : Nat.le tl.reverse.length i := by rw [List.length_reverse]; omega
      have h1 := List.getElem_congr_list hrev h
      rw [h1, List.getElem_append_right hge]
      have hz1 : Nat.sub i tl.reverse.length = 0 := by rw [List.length_reverse]; omega
      have hz2 : Nat.sub (Nat.sub (List.cons a tl).length 1) i = 0 := by dsimp only [List.length]; omega
      have h2 := @List.getElem_congr_idx α [a] (Nat.sub i tl.reverse.length) 0 hz1 (by dsimp only [List.length]; rw [List.length_reverse]; omega)
      have h3 := @List.getElem_congr_idx α (List.cons a tl) (Nat.sub (Nat.sub (List.cons a tl).length 1) i) 0 hz2 (by dsimp only [List.length]; omega)
      exact Eq.trans h2 (Eq.symm h3)

theorem Array.size_reverse {α : Type u} (xs : Array α) : xs.reverse.size = xs.size :=
  List.length_reverse xs.toList

theorem Array.getElem_reverse {α : Type u} {xs : Array α} {i : Nat} (h : Nat.lt i xs.reverse.size) :
    xs.reverse[i]'h = xs[Nat.sub (Nat.sub xs.size 1) i]'(by rw [Array.size_reverse] at h; omega) :=
  List.getElem_reverse h

theorem Array.eq_empty_of_append_eq_empty {α : Type u} {xs ys : Array α} (h : xs ++ ys = #[]) :
    xs = #[] ∧ ys = #[] := by
  cases xs with
  | mk as =>
    cases ys with
    | mk bs =>
      have hlist : List.append as bs = List.nil := congrArg Array.toList h
      cases as with
      | nil =>
        cases bs with
        | nil => exact ⟨rfl, rfl⟩
        | cons b bt => exfalso; exact Nat.succ_ne_zero bt.length (congrArg List.length hlist)
      | cons a at_ => exfalso; exact Nat.succ_ne_zero (List.append at_ bs).length (congrArg List.length hlist)

theorem List.dropLast_singleton {α : Type u} (a : α) : List.dropLast [a] = List.nil := rfl

theorem Nat.two_mul (n : Nat) : 2 * n = n + n := by omega

theorem List.dropLast_append_cons {α : Type u} (l₁ : List α) (a : α) (l₂ : List α) :
    List.dropLast (List.append l₁ (List.cons a l₂)) = List.append l₁ (List.dropLast (List.cons a l₂)) := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change List.cons x (List.dropLast (List.append (List.cons y ys) (List.cons a l₂))) =
        List.cons x (List.append (List.cons y ys) (List.dropLast (List.cons a l₂)))
      rw [ih]

theorem List.foldr_append {α : Type u} {β : Type v} (f : α → β → β) (b : β) (l₁ l₂ : List α) :
    List.foldr f b (List.append l₁ l₂) = List.foldr f (List.foldr f b l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    change f x (List.foldr f b (List.append xs l₂)) = f x (List.foldr f (List.foldr f b l₂) xs)
    rw [ih]

theorem List.foldr_reverse {α : Type u} {β : Type v} (f : α → β → β) (b : β) (l : List α) :
    List.foldr f b l.reverse = List.foldl (fun x y => f y x) b l := by
  revert b
  induction l with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    rw [List.reverse_cons, List.foldr_append]
    exact ih (f x b)

theorem Lean.Grind.NatModule.smul_zero {α : Type u} [inst : Lean.Grind.NatModule α] (n : Nat) :
    @HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) n (@Zero.zero α (@Lean.Grind.NatModule.toZero α inst)) =
      @Zero.zero α (@Lean.Grind.NatModule.toZero α inst) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change @Add.add α (@Lean.Grind.NatModule.toAdd α inst)
      (@HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) k (@Zero.zero α (@Lean.Grind.NatModule.toZero α inst)))
      (@Zero.zero α (@Lean.Grind.NatModule.toZero α inst)) =
      @Zero.zero α (@Lean.Grind.NatModule.toZero α inst)
    rw [ih]
    exact @Lean.Grind.NatModule.add_zero α inst _

def Nat.noConfusionType.{u} (P : Sort u) (v1 v2 : Nat) : Sort u :=
  Nat.casesOn v1
    (Nat.casesOn v2 (P → P) (fun _ => P))
    (fun n1 => Nat.casesOn v2 P (fun n2 => (n1 = n2 → P) → P))

def Nat.noConfusion.{u} {P : Sort u} {v1 v2 : Nat} (h : v1 = v2) : Nat.noConfusionType P v1 v2 :=
  @Eq.rec Nat v1 (fun x _ => Nat.noConfusionType P v1 x)
    (@Nat.rec (fun n => Nat.noConfusionType P n n) (fun p => p) (fun n _ k => k rfl) v1)
    v2 h

def Nat.foldM.{u, v} {m : Type u → Type v} [Monad m] {α : Type u}
    (n : Nat) (f : (i : Nat) → i < n → α → m α) (init : α) : m α :=
  @Nat.rec (fun k => k ≤ n → α → m α)
    (fun _ a => pure a)
    (fun k ih hk a => bind (f (n - (k + 1)) (by omega) a) (fun a' => ih (by omega) a'))
    n (Nat.le_refl n) init

theorem Fin.ext_iff {n : Nat} {a b : Fin n} : a = b ↔ a.val = b.val :=
  Iff.intro (fun h => congrArg Fin.val h) (fun h => Fin.eq_of_val_eq h)

theorem List.drop_append {α : Type u} (i : Nat) (l₁ l₂ : List α) :
    List.drop i (List.append l₁ l₂) = List.append (List.drop i l₁) (List.drop (Nat.sub i l₁.length) l₂) := by
  revert i
  induction l₁ with
  | nil =>
    intro i
    rw [List.drop_nil]
    rw [Nat.sub_zero]
    rfl
  | cons a tl ih =>
    intro i
    cases i with
    | zero =>
      rw [Nat.zero_sub]
      rfl
    | succ k =>
      have h1 : Nat.sub (Nat.succ k) (List.cons a tl).length = Nat.sub k tl.length := Nat.sub_succ_succ k tl.length
      rw [h1]
      exact ih k

theorem List.drop_eq_nil_of_le {α : Type u} {i : Nat} {l : List α} (h : l.length ≤ i) :
    List.drop i l = List.nil := by
  revert i
  induction l with
  | nil => intro i _; cases i <;> rfl
  | cons a tl ih =>
    intro i h
    cases i with
    | zero =>
      simp at h
      omega
    | succ k =>
      have hk : tl.length ≤ k := by
        simp at h
        omega
      exact ih hk

theorem List.take_of_length_le {α : Type u} {i : Nat} {l : List α} (h : l.length ≤ i) :
    List.take i l = l := by
  revert i
  induction l with
  | nil => intro i _; cases i <;> rfl
  | cons a tl ih =>
    intro i h
    cases i with
    | zero =>
      simp at h
      omega
    | succ k =>
      have hk : tl.length ≤ k := by
        simp at h
        omega
      change List.cons a (List.take k tl) = List.cons a tl
      rw [ih hk]

theorem Array.getElem_mem {α : Type u} {xs : Array α} {i : Nat} (h : i < xs.size) :
    xs[i]'h ∈ xs := by
  cases xs with
  | mk l => exact List.getElem_mem h

theorem Lean.Grind.OrderedAdd.add_le_add_right {α : Type u} [LE α] [Add α] [Lean.Grind.OrderedAdd α]
    {a b : α} (c : α) (h : a ≤ b) : a + c ≤ b + c :=
  (Lean.Grind.OrderedAdd.add_le_left_iff c).2 h

theorem Lean.Grind.OrderedAdd.add_le_add_left {α : Type u} [Lean.Grind.NatModule α] [LE α] [Lean.Grind.OrderedAdd α]
    {a b : α} (c : α) (h : a ≤ b) : c + a ≤ c + b := by
  have h1 : c + a = a + c := Lean.Grind.NatModule.add_comm c a
  have h2 : c + b = b + c := Lean.Grind.NatModule.add_comm c b
  rw [h1, h2]
  exact (Lean.Grind.OrderedAdd.add_le_left_iff c).2 h

theorem Lean.Grind.OrderedAdd.add_le_add {α : Type u} [Lean.Grind.NatModule α] [LE α] [Std.IsPreorder α]
    [Lean.Grind.OrderedAdd α] {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Std.IsPreorder.le_trans (a + c) (b + c) (b + d)
    (Lean.Grind.OrderedAdd.add_le_add_right c h1)
    (Lean.Grind.OrderedAdd.add_le_add_left b h2)

theorem Lean.Grind.IntModule.sub_eq_zero_of_eq {α : Type u} [Lean.Grind.IntModule α]
    {a b : α} (h : a = b) : Sub.sub a b = Zero.zero := by
  rw [h]
  exact Lean.Grind.IntModule.sub_self b

theorem Lean.Grind.IntModule.neg_eq_zero_of_eq_zero {α : Type u} [Lean.Grind.IntModule α]
    {a : α} (h : a = Zero.zero) : Neg.neg a = Zero.zero := by
  rw [h]
  exact Lean.Grind.IntModule.neg_zero

theorem Lean.Grind.Field.mul_inv_cancel_of_ofNat {α : Type u} [inst : Lean.Grind.Field α]
    (a : α) (h : a ≠ @OfNat.ofNat α 0 (@instOfNatZero α (@Lean.Grind.NatModule.toZero α (@Lean.Grind.Semiring.toNatModule α (@Lean.Grind.Ring.toSemiring α (@Lean.Grind.CommRing.toRing α (@Lean.Grind.Field.toCommRing α inst))))))) :
    Mul.mul a (Inv.inv a) = One.one :=
  Lean.Grind.Field.mul_inv_cancel a h

theorem Lean.Grind.Field.mul_inv_cancel_left_of_ofNat {α : Type u} [inst : Lean.Grind.Field α]
    (a c : α) (h : a ≠ @OfNat.ofNat α 0 (@instOfNatZero α (@Lean.Grind.NatModule.toZero α (@Lean.Grind.Semiring.toNatModule α (@Lean.Grind.Ring.toSemiring α (@Lean.Grind.CommRing.toRing α (@Lean.Grind.Field.toCommRing α inst))))))) :
    Mul.mul a (Mul.mul (Inv.inv a) c) = c :=
  Lean.Grind.Field.mul_inv_cancel_left a c h

theorem Lean.Grind.Ring.intCast_neg {α : Type u} [inst : Lean.Grind.Ring α] (n : Nat) :
    @IntCast.intCast α (@instIntCastOfRing α inst) (Int.neg (Int.ofNat (Nat.succ n))) =
      Neg.neg (@NatCast.natCast α (@instNatCastOfSemiring α (@Lean.Grind.Ring.toSemiring α inst)) (Nat.succ n)) :=
  Lean.Grind.Ring.intCast_negSucc n

theorem Lean.Grind.NatModule.ofNat_zero {α : Type u} [inst : Lean.Grind.NatModule α] :
    @OfNat.ofNat α 0 (@instOfNatZero α (@Lean.Grind.NatModule.toZero α inst)) =
      @Zero.zero α (@Lean.Grind.NatModule.toZero α inst) := rfl

theorem Lean.Grind.NatModule.zero_nsmul {α : Type u} [inst : Lean.Grind.NatModule α] (a : α) :
    @HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) 0 a =
      @Zero.zero α (@Lean.Grind.NatModule.toZero α inst) := rfl

theorem Lean.Grind.NatModule.nsmul_succ {α : Type u} [inst : Lean.Grind.NatModule α] (n : Nat) (a : α) :
    @HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) (Nat.succ n) a =
      @Add.add α (@Lean.Grind.NatModule.toAdd α inst)
        (@HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) n a) a := rfl

theorem Lean.Grind.NatModule.nsmul_eq_zero_of_eq_zero {α : Type u} [inst : Lean.Grind.NatModule α]
    (n : Nat) {a : α} (h : a = Zero.zero) :
    @HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α inst) n a = Zero.zero := by
  rw [h]
  exact @Lean.Grind.NatModule.nsmul_zero α inst n

theorem Lean.Grind.Semiring.nsmul_eq_ofNat_mul {α : Type u} [inst : Lean.Grind.Semiring α]
    (n : Nat) (x : α) :
    @HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α (@Lean.Grind.Semiring.toNatModule α inst)) n x =
      Mul.mul (@OfNat.ofNat α n (@Lean.Grind.Semiring.toOfNat α inst n)) x := by
  induction n with
  | zero =>
    change Zero.zero = Mul.mul (@OfNat.ofNat α 0 (@Lean.Grind.Semiring.toOfNat α inst 0)) x
    rw [Lean.Grind.Semiring.ofNat_zero, Lean.Grind.Semiring.zero_mul]
  | succ k ih =>
    change Add.add (@HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α (@Lean.Grind.Semiring.toNatModule α inst)) k x) x =
      Mul.mul (@OfNat.ofNat α (Nat.succ k) (@Lean.Grind.Semiring.toOfNat α inst (Nat.succ k))) x
    rw [ih, Lean.Grind.Semiring.ofNat_succ, Lean.Grind.Semiring.right_distrib, Lean.Grind.Semiring.one_mul]

theorem Lean.Grind.IsCharP.nsmul_eq_zero {α : Type u} [inst : Lean.Grind.Semiring α]
    (p : Nat) [cp : Lean.Grind.IsCharP α p] (x : α) :
    @HSMul.hSMul Nat α α (@instHSMulNatOfNatModule α (@Lean.Grind.Semiring.toNatModule α inst)) p x = Zero.zero := by
  rw [Lean.Grind.Semiring.nsmul_eq_ofNat_mul]
  have hpp : Nat.mod p p = Nat.mod 0 p := by
    cases p with
    | zero => rfl
    | succ k =>
      have hpos : Nat.lt 0 (Nat.succ k) := rfl
      have hdiv : Nat.div (Nat.succ k) (Nat.succ k) = 1 := by
        have h1 : Nat.div (Nat.mul 1 (Nat.succ k)) (Nat.succ k) = 1 := Nat.mul_div_cancel 1 hpos
        rw [Nat.one_mul] at h1
        exact h1
      rw [Nat.zero_mod]
      dsimp only [Nat.mod]
      rw [hdiv, Nat.mul_one, Nat.sub_self]
  have hp0 : @OfNat.ofNat α p (@Lean.Grind.Semiring.toOfNat α inst p) =
      @OfNat.ofNat α 0 (@Lean.Grind.Semiring.toOfNat α inst 0) :=
    (@Lean.Grind.IsCharP.ofNat_ext_iff α inst p cp p 0).mpr hpp
  rw [hp0, Lean.Grind.Semiring.ofNat_zero, Lean.Grind.Semiring.zero_mul]

inductive Lean.Grind.Ring.OfSemiring.Q (α : Type u) [Lean.Grind.Semiring α] : Type u
  | ofNat (n : α) : Lean.Grind.Ring.OfSemiring.Q α
  | negSucc (n : α) : Lean.Grind.Ring.OfSemiring.Q α

def Lean.Grind.Ring.OfSemiring.Q.toInt : Lean.Grind.Ring.OfSemiring.Q Nat → Int
  | Lean.Grind.Ring.OfSemiring.Q.ofNat n => Int.ofNat n
  | Lean.Grind.Ring.OfSemiring.Q.negSucc n => Int.negSucc n

def Lean.Grind.Ring.OfSemiring.Q.ofInt : Int → Lean.Grind.Ring.OfSemiring.Q Nat
  | Int.ofNat n => Lean.Grind.Ring.OfSemiring.Q.ofNat n
  | Int.negSucc n => Lean.Grind.Ring.OfSemiring.Q.negSucc n

theorem Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt (x : Int) :
    Lean.Grind.Ring.OfSemiring.Q.toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt x) = x := by
  cases x <;> rfl

theorem Lean.Grind.Ring.OfSemiring.Q.ofInt_toInt (x : Lean.Grind.Ring.OfSemiring.Q Nat) :
    Lean.Grind.Ring.OfSemiring.Q.ofInt (Lean.Grind.Ring.OfSemiring.Q.toInt x) = x := by
  cases x <;> rfl

instance Lean.Grind.Ring.OfSemiring.instAddQNat : Add (Lean.Grind.Ring.OfSemiring.Q Nat) where
  add a b := Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt b.toInt)

instance Lean.Grind.Ring.OfSemiring.instZeroQNat : Zero (Lean.Grind.Ring.OfSemiring.Q Nat) where
  zero := Lean.Grind.Ring.OfSemiring.Q.ofNat 0

instance Lean.Grind.Ring.OfSemiring.instNegQNat : Neg (Lean.Grind.Ring.OfSemiring.Q Nat) where
  neg a := Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.neg a.toInt)

instance Lean.Grind.Ring.OfSemiring.instSubQNat : Sub (Lean.Grind.Ring.OfSemiring.Q Nat) where
  sub a b := Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt (Int.neg b.toInt))

instance Lean.Grind.Ring.OfSemiring.instMulQNat : Mul (Lean.Grind.Ring.OfSemiring.Q Nat) where
  mul a b := Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt b.toInt)

instance Lean.Grind.Ring.OfSemiring.instOneQNat : One (Lean.Grind.Ring.OfSemiring.Q Nat) where
  one := Lean.Grind.Ring.OfSemiring.Q.ofNat 1

instance Lean.Grind.Ring.OfSemiring.instLEQNat : LE (Lean.Grind.Ring.OfSemiring.Q Nat) where
  le a b := Int.le a.toInt b.toInt

instance Lean.Grind.Ring.OfSemiring.instLTQNat : LT (Lean.Grind.Ring.OfSemiring.Q Nat) where
  lt a b := Int.lt a.toInt b.toInt

instance Lean.Grind.Ring.OfSemiring.instNatModuleQNat :
    Lean.Grind.NatModule (Lean.Grind.Ring.OfSemiring.Q Nat) where
  toAdd := Lean.Grind.Ring.OfSemiring.instAddQNat
  toZero := Lean.Grind.Ring.OfSemiring.instZeroQNat
  add_zero := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt (Int.ofNat 0)) = a
    rw [Int.add_zero, Lean.Grind.Ring.OfSemiring.Q.ofInt_toInt]
  zero_add := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add (Int.ofNat 0) a.toInt) = a
    rw [Int.zero_add, Lean.Grind.Ring.OfSemiring.Q.ofInt_toInt]
  add_assoc := fun a b c => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt b.toInt)).toInt c.toInt) =
      Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add b.toInt c.toInt)).toInt)
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Int.add_assoc]
  add_comm := fun a b => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt b.toInt) =
      Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add b.toInt a.toInt)
    rw [Int.add_comm]

instance Lean.Grind.Ring.OfSemiring.instSemiringQNat :
    Lean.Grind.Semiring (Lean.Grind.Ring.OfSemiring.Q Nat) where
  toNatModule := Lean.Grind.Ring.OfSemiring.instNatModuleQNat
  toMul := Lean.Grind.Ring.OfSemiring.instMulQNat
  toOne := Lean.Grind.Ring.OfSemiring.instOneQNat
  toOfNat := fun n => ⟨Lean.Grind.Ring.OfSemiring.Q.ofNat n⟩
  mul_assoc := fun a b c => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt b.toInt)).toInt c.toInt) =
      Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul b.toInt c.toInt)).toInt)
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Int.mul_assoc]
  one_mul := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul (Int.ofNat 1) a.toInt) = a
    rw [Int.one_mul, Lean.Grind.Ring.OfSemiring.Q.ofInt_toInt]
  mul_one := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt (Int.ofNat 1)) = a
    rw [Int.mul_one, Lean.Grind.Ring.OfSemiring.Q.ofInt_toInt]
  zero_mul := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul (Int.ofNat 0) a.toInt) = Lean.Grind.Ring.OfSemiring.Q.ofNat 0
    rw [Int.zero_mul]; rfl
  mul_zero := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt (Int.ofNat 0)) = Lean.Grind.Ring.OfSemiring.Q.ofNat 0
    rw [Int.mul_zero]; rfl
  left_distrib := fun a b c => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add b.toInt c.toInt)).toInt) =
      Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt b.toInt)).toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt c.toInt)).toInt)
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Int.mul_add]
  right_distrib := fun a b c => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt b.toInt)).toInt c.toInt) =
      Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt c.toInt)).toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul b.toInt c.toInt)).toInt)
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Int.add_mul]
  ofNat_zero := rfl
  ofNat_one := rfl
  ofNat_succ := fun _ => rfl

instance Lean.Grind.Ring.OfSemiring.instRingQNat :
    Lean.Grind.Ring (Lean.Grind.Ring.OfSemiring.Q Nat) where
  toSemiring := Lean.Grind.Ring.OfSemiring.instSemiringQNat
  toSub := Lean.Grind.Ring.OfSemiring.instSubQNat
  toNeg := Lean.Grind.Ring.OfSemiring.instNegQNat
  sub_eq_add_neg := fun a b => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt (Int.neg b.toInt)) =
      Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.neg b.toInt)).toInt)
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt]
  neg_add_cancel := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.neg a.toInt)).toInt a.toInt) = Lean.Grind.Ring.OfSemiring.Q.ofNat 0
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Int.neg_add_cancel]; rfl
  add_neg_cancel := fun a => by
    change Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.neg a.toInt)).toInt) = Lean.Grind.Ring.OfSemiring.Q.ofNat 0
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Int.add_neg_cancel]; rfl

instance Lean.Grind.Ring.OfSemiring.instOrderedRingQNat :
    Lean.Grind.OrderedRing (Lean.Grind.Ring.OfSemiring.Q Nat) where
  add_le_left := fun a b c h => by
    change Int.le (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add a.toInt c.toInt)).toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.add b.toInt c.toInt)).toInt
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt]
    exact Int.add_le_add_right h c.toInt
  mul_nonneg := fun a b ha hb => by
    change Int.le (Int.ofNat 0) (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.mul a.toInt b.toInt)).toInt
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt]
    exact Int.mul_nonneg ha hb
  zero_lt_one := by
    change Int.lt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.ofNat 0)).toInt (Lean.Grind.Ring.OfSemiring.Q.ofInt (Int.ofNat 1)).toInt
    rw [Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt, Lean.Grind.Ring.OfSemiring.Q.toInt_ofInt]
    decide

theorem String.Pos.Raw.lt_of_lt_of_le {p q r : String.Pos.Raw} (h1 : p < q) (h2 : q ≤ r) : p < r := by
  cases p; cases q; cases r
  exact Nat.lt_of_lt_of_le h1 h2

theorem String.Pos.Raw.le_trans {p q r : String.Pos.Raw} (h1 : p ≤ q) (h2 : q ≤ r) : p ≤ r := by
  cases p; cases q; cases r
  exact Nat.le_trans h1 h2

theorem String.Pos.Raw.lt_trans {p q r : String.Pos.Raw} (h1 : p < q) (h2 : q < r) : p < r := by
  cases p; cases q; cases r
  exact Nat.lt_trans h1 h2

theorem Lean.Grind.Field.mul_inv_zero {α : Type u} [Lean.Grind.Field α] (a : α) :
    a * (0 : α)⁻¹ = (0 : α) := by
  rw [Lean.Grind.Field.inv_zero, Lean.Grind.Semiring.mul_zero]

theorem Lean.Grind.Field.inv_ne_zero {α : Type u} [Lean.Grind.Field α]
    {a : α} (ha : a ≠ Zero.zero) : Inv.inv a ≠ Zero.zero := by
  intro hi
  have h1 := Lean.Grind.Field.mul_inv_cancel a ha
  rw [hi, Lean.Grind.Semiring.mul_zero] at h1
  have h01 : (Zero.zero : α) = One.one := h1
  have ha0 : a = Zero.zero := by
    rw [← Lean.Grind.Semiring.mul_one a, ← h01, Lean.Grind.Semiring.mul_zero]
  exact ha ha0

theorem Lean.Grind.Field.inv_one_of_ne_zero {α : Type u} [Lean.Grind.Field α]
    (h : (One.one : α) ≠ Zero.zero) : Inv.inv (One.one : α) = One.one := by
  have hm := Lean.Grind.Field.mul_inv_cancel (One.one : α) h
  rw [Lean.Grind.Semiring.one_mul] at hm
  exact hm

theorem Lean.Grind.Field.inv_inv_of_ne_zero {α : Type u} [Lean.Grind.Field α]
    {a : α} (ha : a ≠ Zero.zero) : Inv.inv (Inv.inv a) = a := by
  have hia : Inv.inv a ≠ Zero.zero := Lean.Grind.Field.inv_ne_zero ha
  have h1 := Lean.Grind.Field.inv_mul_cancel a ha
  have h2 := Lean.Grind.Field.mul_inv_cancel (Inv.inv a) hia
  have h3 : Mul.mul (Inv.inv (Inv.inv a)) (Mul.mul (Inv.inv a) a) = Mul.mul (Inv.inv (Inv.inv a)) One.one :=
    congrArg (fun x => Mul.mul (Inv.inv (Inv.inv a)) x) h1
  rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (Inv.inv (Inv.inv a)) (Inv.inv a), h2, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.mul_one] at h3
  exact Eq.symm h3

theorem Lean.Grind.Field.mul_inv_rev_of_ne_zero {α : Type u} [Lean.Grind.Field α]
    {a b : α} (ha : a ≠ Zero.zero) (hb : b ≠ Zero.zero) :
    Inv.inv (Mul.mul a b) = Mul.mul (Inv.inv b) (Inv.inv a) := by
  have hab : Mul.mul a b ≠ Zero.zero := by
    intro h0
    have h1 : Mul.mul (Inv.inv a) (Mul.mul a b) = Mul.mul (Inv.inv a) Zero.zero :=
      congrArg (fun x => Mul.mul (Inv.inv a) x) h0
    rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel a ha, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.mul_zero] at h1
    exact hb h1
  have h1 := Lean.Grind.Field.mul_inv_cancel (Mul.mul a b) hab
  have h2 : Mul.mul (Mul.mul (Inv.inv b) (Inv.inv a)) (Mul.mul (Mul.mul a b) (Inv.inv (Mul.mul a b))) =
      Mul.mul (Mul.mul (Inv.inv b) (Inv.inv a)) One.one :=
    congrArg (fun x => Mul.mul (Mul.mul (Inv.inv b) (Inv.inv a)) x) h1
  have h3 : Mul.mul (Mul.mul (Inv.inv b) (Inv.inv a)) (Mul.mul a b) = One.one := by
    rw [Lean.Grind.Semiring.mul_assoc (Inv.inv b), ← Lean.Grind.Semiring.mul_assoc (Inv.inv a) a b,
        Lean.Grind.Field.inv_mul_cancel a ha, Lean.Grind.Semiring.one_mul, Lean.Grind.Field.inv_mul_cancel b hb]
  rw [← Lean.Grind.Semiring.mul_assoc, h3, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.mul_one] at h2
  exact h2

theorem Lean.Grind.Field.div_eq_iff {α : Type u} [Lean.Grind.Field α]
    {a b c : α} (hb : b ≠ Zero.zero) :
    Mul.mul a (Inv.inv b) = c ↔ a = Mul.mul c b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => Mul.mul x b) h
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel b hb, Lean.Grind.Semiring.mul_one] at h1
    exact h1
  · intro h
    rw [h, Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel b hb, Lean.Grind.Semiring.mul_one]

theorem Lean.Grind.Field.div_add_div {α : Type u} [Lean.Grind.Field α]
    (a b c d : α) (hb : b ≠ Zero.zero) (hd : d ≠ Zero.zero) :
    Add.add (Mul.mul a (Inv.inv b)) (Mul.mul c (Inv.inv d)) =
      Mul.mul (Add.add (Mul.mul a d) (Mul.mul c b)) (Inv.inv (Mul.mul b d)) := by
  have hbd : Mul.mul b d ≠ Zero.zero := by
    intro h0
    have h1 := congrArg (fun x => Mul.mul (Inv.inv b) x) h0
    rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel b hb, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.mul_zero] at h1
    exact hd h1
  apply Eq.symm
  rw [Lean.Grind.Field.div_eq_iff hbd]
  apply Eq.symm
  rw [Lean.Grind.Semiring.right_distrib]
  have h1 : Mul.mul (Mul.mul a (Inv.inv b)) (Mul.mul b d) = Mul.mul a d := by
    rw [Lean.Grind.Semiring.mul_assoc a, ← Lean.Grind.Semiring.mul_assoc (Inv.inv b) b d,
        Lean.Grind.Field.inv_mul_cancel b hb, Lean.Grind.Semiring.one_mul]
  have h2 : Mul.mul (Mul.mul c (Inv.inv d)) (Mul.mul b d) = Mul.mul c b := by
    rw [Lean.Grind.CommSemiring.mul_comm b d, Lean.Grind.Semiring.mul_assoc c,
        ← Lean.Grind.Semiring.mul_assoc (Inv.inv d) d b,
        Lean.Grind.Field.inv_mul_cancel d hd, Lean.Grind.Semiring.one_mul]
  rw [h1, h2]

theorem Std.LawfulOrderLT.le_of_lt {α : Type u} [LT α] [LE α] [Std.LawfulOrderLT α]
    {a b : α} (h : LT.lt a b) : LE.le a b :=
  ((Std.LawfulOrderLT.lt_iff a b).mp h).1

theorem Std.LawfulOrderLT.not_le_of_lt {α : Type u} [LT α] [LE α] [Std.LawfulOrderLT α]
    {a b : α} (h : LT.lt a b) : Not (LE.le b a) :=
  ((Std.LawfulOrderLT.lt_iff a b).mp h).2

theorem Lean.Grind.OrderedRing.le_of_not_le {α : Type u} [LE α] [Std.IsLinearOrder α]
    {a b : α} (h : Not (LE.le a b)) : LE.le b a :=
  Or.elim (Std.IsLinearOrder.le_total a b) (fun hab => False.elim (h hab)) (fun hba => hba)

theorem Lean.Grind.OrderedRing.zero_le_one {α : Type u} [sr : Lean.Grind.Semiring α] [le : LE α] [lt : LT α]
    [law : Std.LawfulOrderLT α] [ord : Lean.Grind.OrderedRing α] : @LE.le α le Zero.zero One.one := by
  exact ((Std.LawfulOrderLT.lt_iff (Zero.zero : α) (One.one : α)).mp (@Lean.Grind.OrderedRing.zero_lt_one α sr le lt ord)).1

theorem Lean.Grind.OrderedRing.sub_nonneg_of_le {α : Type u} [Lean.Grind.Ring α] [LE α] [LT α]
    [Lean.Grind.OrderedRing α] {a b : α} (h : LE.le a b) : LE.le Zero.zero (Sub.sub b a) := by
  have h1 := Lean.Grind.OrderedRing.add_le_left a b (Neg.neg a) h
  rw [Lean.Grind.IntModule.add_neg_cancel a] at h1
  rw [Lean.Grind.IntModule.sub_eq_add_neg]
  exact h1

theorem Lean.Grind.OrderedRing.le_of_sub_nonneg {α : Type u} [Lean.Grind.Ring α] [LE α] [LT α]
    [Lean.Grind.OrderedRing α] {a b : α} (h : LE.le Zero.zero (Sub.sub b a)) : LE.le a b := by
  rw [Lean.Grind.IntModule.sub_eq_add_neg] at h
  have h1 := Lean.Grind.OrderedRing.add_le_left Zero.zero (Add.add b (Neg.neg a)) a h
  rw [Lean.Grind.NatModule.zero_add, Lean.Grind.NatModule.add_assoc, Lean.Grind.IntModule.neg_add_cancel, Lean.Grind.NatModule.add_zero] at h1
  exact h1

theorem Lean.Grind.OrderedRing.add_nonneg {α : Type u} [Lean.Grind.Semiring α] [LE α] [LT α]
    [Lean.Grind.OrderedRing α] [Std.IsPreorder α]
    {a b : α} (ha : LE.le Zero.zero a) (hb : LE.le Zero.zero b) : LE.le Zero.zero (Add.add a b) := by
  have h1 := Lean.Grind.OrderedRing.add_le_left Zero.zero a b ha
  rw [Lean.Grind.NatModule.zero_add] at h1
  exact Std.IsPreorder.le_trans Zero.zero b (Add.add a b) hb h1

theorem Lean.Grind.OrderedRing.natMul_nonneg {α : Type u} [Lean.Grind.Semiring α] [LE α] [LT α]
    [Lean.Grind.OrderedRing α] [Std.IsPreorder α]
    (k : Nat) {a : α} (ha : LE.le Zero.zero a) :
    LE.le Zero.zero (Mul.mul (@OfNat.ofNat α k (@Lean.Grind.Semiring.toOfNat α _ k)) a) := by
  induction k with
  | zero =>
    rw [Lean.Grind.Semiring.ofNat_zero, Lean.Grind.Semiring.zero_mul]
    exact Std.IsPreorder.le_refl Zero.zero
  | succ n ih =>
    rw [Lean.Grind.Semiring.ofNat_succ, Lean.Grind.Semiring.right_distrib, Lean.Grind.Semiring.one_mul]
    exact Lean.Grind.OrderedRing.add_nonneg ih ha

theorem Lean.Grind.OrderedRing.ofNat_nonneg {α : Type u} [Lean.Grind.Semiring α] [LE α] [LT α]
    [Std.IsPreorder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k : Nat) :
    LE.le Zero.zero (@OfNat.ofNat α k (@Lean.Grind.Semiring.toOfNat α _ k)) := by
  induction k with
  | zero =>
    rw [Lean.Grind.Semiring.ofNat_zero]
    exact Std.IsPreorder.le_refl Zero.zero
  | succ n ih =>
    rw [Lean.Grind.Semiring.ofNat_succ]
    exact Lean.Grind.OrderedRing.add_nonneg ih Lean.Grind.OrderedRing.zero_le_one

theorem Lean.Grind.OrderedRing.natCast_nonneg {α : Type u} [Lean.Grind.Semiring α] [LE α] [LT α]
    [Std.IsPreorder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k : Nat) :
    LE.le Zero.zero (@NatCast.natCast α (@Lean.Grind.Semiring.natCast α _) k) := by
  induction k with
  | zero =>
    rw [Lean.Grind.Semiring.natCast_zero]
    exact Std.IsPreorder.le_refl Zero.zero
  | succ n ih =>
    rw [Lean.Grind.Semiring.natCast_succ]
    exact Lean.Grind.OrderedRing.add_nonneg ih Lean.Grind.OrderedRing.zero_le_one

theorem Lean.Grind.OrderedRing.neg_le_zero_of_nonneg {α : Type u} [Lean.Grind.Ring α] [LE α] [LT α]
    [Lean.Grind.OrderedRing α] {a : α} (ha : LE.le Zero.zero a) : LE.le (Neg.neg a) Zero.zero := by
  have h1 := Lean.Grind.OrderedRing.add_le_left Zero.zero a (Neg.neg a) ha
  rw [Lean.Grind.NatModule.zero_add, Lean.Grind.IntModule.add_neg_cancel] at h1
  exact h1

theorem List.flatten_ne_nil_iff {α : Type u} {l : List (List α)} :
    l.flatten ≠ [] ↔ ∃ xs, xs ∈ l ∧ xs ≠ [] := by
  induction l with
  | nil =>
    constructor
    · intro h; exact False.elim (h rfl)
    · intro ⟨xs, hm, _⟩; exact False.elim hm
  | cons a as ih =>
    cases a with
    | nil =>
      constructor
      · intro h
        have ⟨xs, hm, hne⟩ := ih.mp h
        exact ⟨xs, Or.inr hm, hne⟩
      · intro ⟨xs, hm, hne⟩
        cases hm with
        | inl heq => exact False.elim (hne heq)
        | inr hm2 => exact ih.mpr ⟨xs, hm2, hne⟩
    | cons x xs =>
      constructor
      · intro _
        exact ⟨x :: xs, Or.inl rfl, List.cons_ne_nil x xs⟩
      · intro _
        exact List.cons_ne_nil x (xs ++ as.flatten)

theorem List.getLast_mem {α : Type u} {l : List α} (h : l ≠ []) : l.getLast h ∈ l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a as ih =>
    cases as with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr (ih (List.cons_ne_nil b bs))

theorem List.eq_nil_or_concat {α : Type u} (l : List α) :
    l = [] ∨ ∃ (L : List α) (b : α), l = L ++ [b] := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    cases ih with
    | inl hnil =>
      rw [hnil]
      exact Or.inr ⟨[], a, rfl⟩
    | inr h =>
      rcases h with ⟨L, b, heq⟩
      rw [heq]
      exact Or.inr ⟨a :: L, b, rfl⟩

theorem Lean.Grind.OrderedRing.add_le_add {α : Type u} [Lean.Grind.Ring α] [LE α] [LT α]
    [Std.IsPreorder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    {a b c d : α} (hab : LE.le a b) (hcd : LE.le c d) : LE.le (Add.add a c) (Add.add b d) := by
  have h1 : LE.le (Add.add a c) (Add.add b c) := Lean.Grind.OrderedRing.add_le_left a b c hab
  have h2 : LE.le (Add.add c b) (Add.add d b) := Lean.Grind.OrderedRing.add_le_left c d b hcd
  rw [Lean.Grind.NatModule.add_comm c b, Lean.Grind.NatModule.add_comm d b] at h2
  exact Std.IsPreorder.le_trans (Add.add a c) (Add.add b c) (Add.add b d) h1 h2

theorem Lean.Grind.OrderedRing.not_one_le_zero {α : Type u} [sr : Lean.Grind.Ring α] [le : LE α] [lt : LT α]
    [Std.IsPreorder α] [Std.LawfulOrderLT α] [ord : Lean.Grind.OrderedRing α]
    (h : LE.le One.one Zero.zero) : False := by
  exact ((Std.LawfulOrderLT.lt_iff (Zero.zero : α) (One.one : α)).mp (@Lean.Grind.OrderedRing.zero_lt_one α _ le lt ord)).2 h

theorem Lean.Grind.OrderedRing.eq_zero_of_nonneg_of_not_pos {α : Type u} [Lean.Grind.Ring α] [LE α] [LT α]
    [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    {a : α} (h0 : LE.le Zero.zero a) (hnp : Not (LT.lt Zero.zero a))
    (hem : LE.le a Zero.zero ∨ Not (LE.le a Zero.zero)) : a = Zero.zero := by
  have hle : LE.le a Zero.zero := by
    cases hem with
    | inl h => exact h
    | inr hna =>
      exact False.elim (hnp ((Std.LawfulOrderLT.lt_iff (Zero.zero : α) a).mpr ⟨h0, hna⟩))
  exact Std.IsPartialOrder.le_antisymm a Zero.zero hle h0

theorem Lean.Grind.OrderedRing.neg_mul_natCast_nonpos {α : Type u} [Lean.Grind.CommRing α] [LE α] [LT α]
    [Std.IsPreorder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k a : Nat) :
    LE.le (Mul.mul (Neg.neg (@OfNat.ofNat α k (@Lean.Grind.Semiring.toOfNat α _ k))) (@NatCast.natCast α (@Lean.Grind.Semiring.natCast α _) a)) Zero.zero := by
  have ha : LE.le Zero.zero (@NatCast.natCast α (@Lean.Grind.Semiring.natCast α _) a) :=
    Lean.Grind.OrderedRing.natCast_nonneg a
  have hmul := Lean.Grind.OrderedRing.natMul_nonneg k ha
  have hneg := Lean.Grind.OrderedRing.neg_le_zero_of_nonneg hmul
  rw [← Lean.Grind.Ring.neg_mul] at hneg
  exact hneg
