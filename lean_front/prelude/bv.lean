-- lean_front/prelude/bv.lean
-- 0-Axiom Constructive `BitVec` Theorem Library (`toNat`, `toInt`, `getLsbD`, `msb`, shifts, bitwise).
-- Loaded lazily via `Elaborator.ensure_bv_prelude()` (0ms overhead for non-BitVec files; axioms = []).

theorem dif_pos.{u} {α : Sort u} {c : Prop} [inst : Decidable c] {t : c → α} {e : ¬ c → α} (hc : c) : dite c t e = t hc := by
  cases inst with
  | isFalse hnc => exfalso; exact hnc hc
  | isTrue hc' => rfl

theorem BitVec.toNat_ofNat {w n : Nat} : (BitVec.ofNat w n).toNat = Nat.mod n (Nat.pow 2 w) := by
  dsimp only [BitVec.ofNat, BitVec.toNat]
  have hlt : Nat.lt (Nat.mod n (Nat.pow 2 w)) (Nat.pow 2 w) := Nat.mod_lt n (Nat.two_pow_pos w)
  have hd : dite (Nat.lt (Nat.mod n (Nat.pow 2 w)) (Nat.pow 2 w)) (fun h => BitVec.mk (Nat.mod n (Nat.pow 2 w)) h) (fun _ => BitVec.mk 0 (Nat.two_pow_pos w)) = BitVec.mk (Nat.mod n (Nat.pow 2 w)) hlt := dif_pos hlt
  rw [hd]

theorem BitVec.eq_of_toNat_eq {w : Nat} {x y : BitVec w} (h : x.toNat = y.toNat) : x = y := by
  revert h
  cases x with
  | mk xv xlt =>
    cases y with
    | mk yv ylt =>
      intro h
      dsimp only [BitVec.toNat] at h
      revert xlt
      rw [h]
      intro xlt
      rfl

theorem BitVec.eq_of_getLsbD_eq {w : Nat} {x y : BitVec w} (h : ∀ (i : Nat), Nat.lt i w → x.getLsbD i = y.getLsbD i) : x = y :=
  BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq_lt w x.toNat y.toNat x.isLt y.isLt h)

theorem BitVec.toNat_ofInt {w : Nat} {i : Int} : (BitVec.ofInt w i).toNat = Int.toNat (Int.mod i (Int.ofNat (Nat.pow 2 w))) := by
  dsimp only [BitVec.ofInt]
  rw [BitVec.toNat_ofNat]
  have hp : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 w)) := Nat.two_pow_pos w
  have hnn : Int.le (Int.ofNat 0) (Int.mod i (Int.ofNat (Nat.pow 2 w))) := Int.emod_nonneg_nat i hp
  have hlt : Int.lt (Int.mod i (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 w)) := Int.emod_lt i hp
  have hnat : Nat.lt (Int.toNat (Int.mod i (Int.ofNat (Nat.pow 2 w)))) (Nat.pow 2 w) := by omega
  exact Nat.mod_eq_of_lt hnat

theorem BitVec.toInt_eq_toNat_cond {w : Nat} {x : BitVec w} :
    x.toInt = if Nat.lt (Nat.mul 2 x.toNat) (Nat.pow 2 w) then Int.ofNat x.toNat else Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w)) := rfl

theorem BitVec.le_toInt {w : Nat} (x : BitVec w) : Int.le (Int.neg (Int.ofNat (Nat.pow 2 (Nat.sub w 1)))) x.toInt := by
  revert x
  cases w with
  | zero =>
    intro x
    have hx : Nat.lt x.toNat 1 := x.isLt
    have h20 : Nat.pow 2 (Nat.sub 0 1) = 1 := rfl
    rw [h20]
    dsimp only [BitVec.toInt]
    have hx0 : x.toNat = 0 := by omega
    split <;> omega
  | succ k =>
    intro x
    have hx : Nat.lt x.toNat (Nat.pow 2 (Nat.succ k)) := x.isLt
    dsimp only [BitVec.toInt]
    have hpw : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
    have hsub : Nat.sub (Nat.succ k) 1 = k := Nat.add_sub_cancel k 1
    rw [hsub]
    split
    · omega
    · omega

theorem BitVec.toInt_lt {w : Nat} {x : BitVec w} : Int.lt x.toInt (Int.ofNat (Nat.pow 2 (Nat.sub w 1))) := by
  revert x
  cases w with
  | zero =>
    intro x
    have hx : Nat.lt x.toNat 1 := x.isLt
    have h20 : Nat.pow 2 (Nat.sub 0 1) = 1 := rfl
    rw [h20]
    dsimp only [BitVec.toInt]
    have hx0 : x.toNat = 0 := by omega
    split <;> omega
  | succ k =>
    intro x
    change Int.lt x.toInt (Int.ofNat (Nat.pow 2 k))
    have hx : Nat.lt x.toNat (Nat.pow 2 (Nat.succ k)) := x.isLt
    dsimp only [BitVec.toInt]
    have hpw : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
    split <;> omega

theorem Int.emod_eq_self_of_bounds {a : Int} {b : Nat} (h0 : Int.le (Int.ofNat 0) a) (hlt : Int.lt a (Int.ofNat b)) : Int.mod a (Int.ofNat b) = a := by
  have hb : Nat.lt 0 b := by omega
  have hq0 : Int.le (Int.ofNat 0) (Int.div a (Int.ofNat b)) := Int.le_ediv_of_mul_le_nat hb (by rw [Int.mul_zero]; exact h0)
  have hq1 : Int.lt (Int.div a (Int.ofNat b)) (Int.ofNat 1) := Int.ediv_lt_of_lt_mul hb (by rw [Int.one_mul]; exact hlt)
  have hq : Int.div a (Int.ofNat b) = Int.ofNat 0 := by omega
  dsimp only [Int.mod]
  rw [hq, Int.mul_zero]
  omega

theorem Int.emod_add_eq_of_neg {a : Int} {b : Nat} (hlo : Int.le (Int.neg (Int.ofNat b)) a) (hlt : Int.lt a (Int.ofNat 0)) : Int.mod a (Int.ofNat b) = Int.add a (Int.ofNat b) := by
  have hb : Nat.lt 0 b := by omega
  have hq1 : Int.le (Int.neg (Int.ofNat 1)) (Int.div a (Int.ofNat b)) := Int.le_ediv_of_mul_le_nat hb (by rw [Int.mul_neg, Int.mul_one]; exact hlo)
  have hq0 : Int.lt (Int.div a (Int.ofNat b)) (Int.ofNat 0) := Int.ediv_lt_of_lt_mul hb (by rw [Int.zero_mul]; exact hlt)
  have hq : Int.div a (Int.ofNat b) = Int.neg (Int.ofNat 1) := by omega
  have heq : Int.add (Int.mul (Int.ofNat b) (Int.div a (Int.ofNat b))) (Int.mod a (Int.ofNat b)) = a := Int.ediv_add_emod a (Int.ofNat b)
  rw [hq, Int.mul_neg, Int.mul_one] at heq
  omega

theorem Int.emod_eq_of_lt {a b : Int} (h0 : Int.le (Int.ofNat 0) a) (hlt : Int.lt a b) : Int.mod a b = a := by
  revert hlt; revert h0
  cases b with
  | ofNat bn => intro h0 hlt; exact Int.emod_eq_self_of_bounds h0 hlt
  | negSucc bn => intro h0 hlt; omega

theorem Int.div_negSucc (a : Int) (k : Nat) :
    Int.div a (Int.negSucc k) = Int.neg (Int.div a (Int.ofNat (Nat.succ k))) := by
  cases a with
  | ofNat an => rfl
  | negSucc an => rfl

theorem Int.mod_negSucc (a : Int) (k : Nat) :
    Int.mod a (Int.negSucc k) = Int.mod a (Int.ofNat (Nat.succ k)) := by
  dsimp only [Int.mod]
  rw [Int.div_negSucc]
  have hn : Int.negSucc k = Int.neg (Int.ofNat (Nat.succ k)) := rfl
  rw [hn, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem Int.add_emod_right_pos (a : Int) (k : Nat) :
    Int.mod (Int.add a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k)) = Int.mod a (Int.ofNat (Nat.succ k)) := by
  have hb : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.succ k)) := by omega
  have hk : Nat.lt 0 (Nat.succ k) := by omega
  have heq1 := Int.ediv_add_emod a (Int.ofNat (Nat.succ k))
  have hr0 := Int.emod_nonneg_nat a hk
  have hr1 := Int.emod_lt a hk
  have hdiv_ge : Int.le (Int.add (Int.div a (Int.ofNat (Nat.succ k))) (Int.ofNat 1))
      (Int.div (Int.add a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k))) := by
    apply Int.le_ediv_of_mul_le hb
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (Int.div a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k))]
    omega
  have hdiv_lt : Int.lt (Int.div (Int.add a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k)))
      (Int.add (Int.add (Int.div a (Int.ofNat (Nat.succ k))) (Int.ofNat 1)) (Int.ofNat 1)) := by
    apply Int.ediv_lt_of_lt_mul hb
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_comm (Int.div a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k))]
    omega
  have hdiv : Int.div (Int.add a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k)) =
      Int.add (Int.div a (Int.ofNat (Nat.succ k))) (Int.ofNat 1) := by omega
  have heq2 := Int.ediv_add_emod (Int.add a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k))
  rw [hdiv, Int.mul_add, Int.mul_one] at heq2
  omega

theorem Int.add_emod_right (a b : Int) : Int.mod (Int.add a b) b = Int.mod a b := by
  cases b with
  | ofNat bn =>
    cases bn with
    | zero =>
      change Int.mod (Int.add a (Int.ofNat 0)) (Int.ofNat 0) = Int.mod a (Int.ofNat 0)
      rw [Int.add_zero]
    | succ k => exact Int.add_emod_right_pos a k
  | negSucc k =>
    rw [Int.mod_negSucc, Int.mod_negSucc]
    have hback : Int.add (Int.add a (Int.negSucc k)) (Int.ofNat (Nat.succ k)) = a := by
      have hn : Int.negSucc k = Int.neg (Int.ofNat (Nat.succ k)) := rfl
      rw [hn]; omega
    have hs := Int.add_emod_right_pos (Int.add a (Int.negSucc k)) k
    rw [hback] at hs
    exact Eq.symm hs

theorem Int.ediv_mul_add_emod (a b : Int) : Int.add (Int.mul (Int.div a b) b) (Int.mod a b) = a := by
  rw [Int.mul_comm]; exact Int.ediv_add_emod a b

theorem Int.emod_nonneg (a : Int) {b : Int} (hb : b ≠ 0) : Int.le (Int.ofNat 0) (Int.mod a b) := by
  cases b with
  | ofNat n =>
    cases n with
    | zero => exfalso; exact hb rfl
    | succ k => exact Int.emod_nonneg_nat a (Nat.succ_le_succ (Nat.zero_le k))
  | negSucc k =>
    rw [Int.mod_negSucc]
    exact Int.emod_nonneg_nat a (Nat.succ_le_succ (Nat.zero_le k))

theorem Int.emod_lt_of_pos (a : Int) {b : Int} (hb : Int.lt (Int.ofNat 0) b) : Int.lt (Int.mod a b) b := by
  cases b with
  | ofNat n => exact Int.emod_lt a hb
  | negSucc k => exfalso; omega

theorem Int.ediv_nonneg {a b : Int} (ha : Int.le (Int.ofNat 0) a) (hb : Int.le (Int.ofNat 0) b) :
    Int.le (Int.ofNat 0) (Int.div a b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => dsimp only [Int.div]; exact Nat.zero_le _
    | negSucc n => exfalso; omega
  | negSucc m => exfalso; omega

theorem Int.emod_self {a : Int} : Int.mod a a = Int.ofNat 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have hpos : Nat.lt 0 (Nat.succ k) := Nat.succ_le_succ (Nat.zero_le k)
      have hd1 : Nat.div (Nat.add 0 (Nat.mul (Nat.succ k) 1)) (Nat.succ k) = Nat.add (Nat.div 0 (Nat.succ k)) 1 :=
        Nat.add_mul_div_left 0 1 hpos
      rw [Nat.zero_add, Nat.mul_one] at hd1
      have hd0 : Nat.div 0 (Nat.succ k) = 0 := Nat.div_eq_of_lt hpos
      rw [hd0, Nat.zero_add] at hd1
      dsimp only [Int.mod, Int.div, Int.sub]
      rw [hd1]; omega
  | negSucc k =>
    rw [Int.mod_negSucc]
    have hlt : Nat.lt k (Nat.succ k) := Nat.le_refl (Nat.succ k)
    have hd0 : Nat.div k (Nat.succ k) = 0 := Nat.div_eq_of_lt hlt
    dsimp only [Int.mod, Int.div, Int.sub]
    rw [hd0]
    have hm : Int.mul (Int.ofNat (Nat.succ k)) (Int.negSucc 0) = Int.neg (Int.ofNat (Nat.succ k)) := by
      have h1 : Int.negSucc 0 = Int.neg (Int.ofNat 1) := rfl
      rw [h1, Int.mul_neg, Int.mul_one]
    rw [hm, Int.neg_neg]
    have hn : Int.negSucc k = Int.neg (Int.ofNat (Nat.succ k)) := rfl
    rw [hn]; omega

theorem Int.mul_le_mul_of_nonneg_right {a b c : Int} (h : Int.le a b) (hc : Int.le (Int.ofNat 0) c) :
    Int.le (Int.mul a c) (Int.mul b c) := by
  cases c with
  | ofNat w =>
    rw [Int.mul_comm a (Int.ofNat w), Int.mul_comm b (Int.ofNat w)]
    exact Int.mul_le_mul_ofNat_left w h
  | negSucc k => exfalso; omega

theorem BitVec.ofInt_toInt {w : Nat} {x : BitVec w} : BitVec.ofInt w x.toInt = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hx : Nat.lt x.toNat (Nat.pow 2 w) := x.isLt
  dsimp only [BitVec.toInt]
  split
  · have hmod : Int.mod (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w)) = Int.ofNat x.toNat :=
      Int.emod_eq_self_of_bounds (by omega) (by omega)
    rw [hmod]; try rfl
  · have hmod : Int.mod (Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 w)) = Int.add (Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 w)) :=
      Int.emod_add_eq_of_neg (by omega) (by omega)
    rw [hmod]; omega

theorem BitVec.toNat_and {w : Nat} {x y : BitVec w} : (BitVec.and x y).toNat = Nat.land x.toNat y.toNat := by
  dsimp only [BitVec.and]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow x.toNat y.isLt)

theorem BitVec.toNat_or {w : Nat} {x y : BitVec w} : (BitVec.or x y).toNat = Nat.lor x.toNat y.toNat := by
  dsimp only [BitVec.or]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow x.isLt y.isLt)

theorem BitVec.toNat_shiftLeft {w : Nat} {x : BitVec w} {s : Nat} : (BitVec.shiftLeft x s).toNat = Nat.mod (Nat.shl x.toNat s) (Nat.pow 2 w) :=
  BitVec.toNat_ofNat

theorem BitVec.toNat_ushiftRight {w : Nat} {x : BitVec w} {s : Nat} : (BitVec.ushiftRight x s).toNat = Nat.shr x.toNat s := by
  dsimp only [BitVec.ushiftRight]
  rw [BitVec.toNat_ofNat]
  have hx : Nat.lt x.toNat (Nat.pow 2 w) := x.isLt
  have hs : Nat.le 1 (Nat.pow 2 s) := Nat.two_pow_pos s
  have hdiv : Nat.le (Nat.div x.toNat (Nat.pow 2 s)) x.toNat := by
    have hm : Nat.le (Nat.mul 1 (Nat.div x.toNat (Nat.pow 2 s))) (Nat.mul (Nat.pow 2 s) (Nat.div x.toNat (Nat.pow 2 s))) :=
      Nat.mul_le_mul_right (Nat.div x.toNat (Nat.pow 2 s)) hs
    rw [Nat.one_mul] at hm
    exact Nat.le_trans hm (Nat.div_mul_le x.toNat (Nat.pow 2 s))
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdiv hx)

theorem BitVec.toInt_ofInt_of_bounds {k : Nat} {q : Int}
    (hlo : Int.le (Int.neg (Int.ofNat (Nat.pow 2 k))) q)
    (hhi : Int.lt q (Int.ofNat (Nat.pow 2 k))) :
    (BitVec.ofInt (Nat.succ k) q).toInt = q := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
  have hpw : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
  by_cases h0 : Int.le (Int.ofNat 0) q
  · have hmod : Int.mod q (Int.ofNat (Nat.pow 2 (Nat.succ k))) = q := Int.emod_eq_self_of_bounds h0 (by omega)
    rw [hmod]; split <;> omega
  · have hmod : Int.mod q (Int.ofNat (Nat.pow 2 (Nat.succ k))) = Int.add q (Int.ofNat (Nat.pow 2 (Nat.succ k))) := Int.emod_add_eq_of_neg (by omega) (by omega)
    rw [hmod]; split <;> omega

theorem BitVec.toInt_sshiftRight {w : Nat} {x : BitVec w} {s : Nat} : (x.sshiftRight s).toInt = Int.shiftRight x.toInt s := by
  dsimp only [BitVec.sshiftRight]
  rw [Int.shiftRight_eq_div_pow]
  revert x
  cases w with
  | zero =>
    intro x
    have hx0 : x.toInt = Int.ofNat 0 := by
      have hxn : Nat.lt x.toNat 1 := x.isLt
      dsimp only [BitVec.toInt]; split <;> omega
    rw [hx0]
  | succ k =>
    intro x
    have hlo : Int.le (Int.neg (Int.ofNat (Nat.pow 2 k))) x.toInt := BitVec.le_toInt x
    have hhi : Int.lt x.toInt (Int.ofNat (Nat.pow 2 k)) := BitVec.toInt_lt
    have hpos : Nat.lt 0 (Nat.pow 2 s) := Nat.two_pow_pos s
    have hpos_i : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 s)) := hpos
    have h1 : Nat.le 1 (Nat.pow 2 s) := Nat.two_pow_pos s
    have hmul_le : Nat.le (Nat.pow 2 k) (Nat.mul (Nat.pow 2 k) (Nat.pow 2 s)) := by
      have hm := Nat.mul_le_mul_left (Nat.pow 2 k) h1
      rw [Nat.mul_one] at hm; exact hm
    have hmul_i : Int.le (Int.ofNat (Nat.pow 2 k)) (Int.mul (Int.ofNat (Nat.pow 2 k)) (Int.ofNat (Nat.pow 2 s))) := hmul_le
    have hq_lo : Int.le (Int.neg (Int.ofNat (Nat.pow 2 k))) (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) := by
      apply Int.le_ediv_of_mul_le_nat hpos
      rw [Int.mul_neg, Int.mul_comm]
      omega
    have hq_hi : Int.lt (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 k)) := by
      apply Int.ediv_lt_of_lt_mul hpos_i
      omega
    exact BitVec.toInt_ofInt_of_bounds hq_lo hq_hi

theorem BitVec.getLsbD_zero {w i : Nat} : (BitVec.ofNat w 0).getLsbD i = false := by
  dsimp only [BitVec.getLsbD]
  rw [BitVec.toNat_ofNat]
  try exact Nat.testBit_zero i

theorem BitVec.getLsbD_and {w : Nat} {x y : BitVec w} {i : Nat} : (BitVec.and x y).getLsbD i = Bool.and (x.getLsbD i) (y.getLsbD i) := by
  dsimp only [BitVec.getLsbD]; rw [BitVec.toNat_and]; exact Nat.testBit_land x.toNat y.toNat i

theorem BitVec.getLsbD_or {w : Nat} {x y : BitVec w} {i : Nat} : (BitVec.or x y).getLsbD i = Bool.or (x.getLsbD i) (y.getLsbD i) := by
  dsimp only [BitVec.getLsbD]; rw [BitVec.toNat_or]; exact Nat.testBit_lor x.toNat y.toNat i

theorem BitVec.msb_eq_getLsbD_last {w : Nat} {x : BitVec w} : x.msb = x.getLsbD (Nat.sub w 1) := rfl

theorem BitVec.msb_or {w : Nat} {x y : BitVec w} : (BitVec.or x y).msb = Bool.or x.msb y.msb := by
  dsimp only [BitVec.msb]; exact BitVec.getLsbD_or

theorem BitVec.and_assoc {w : Nat} (a b c : BitVec w) : BitVec.and (BitVec.and a b) c = BitVec.and a (BitVec.and b c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and]
  have hb : ∀ (x y z : Bool), Bool.and (Bool.and x y) z = Bool.and x (Bool.and y z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  exact hb (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)

theorem BitVec.and_self {w : Nat} (a : BitVec w) : BitVec.and a a = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and]
  have hb : ∀ (x : Bool), Bool.and x x = x := by intro x; cases x <;> rfl
  exact hb (a.getLsbD i)

theorem BitVec.or_zero {w : Nat} {a : BitVec w} : BitVec.or a (BitVec.ofNat w 0) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_false]

theorem BitVec.zero_or {w : Nat} {a : BitVec w} : BitVec.or (BitVec.ofNat w 0) a = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or]

theorem Nat.testBit_mod_two_pow (n w i : Nat) : Nat.testBit (Nat.mod n (Nat.pow 2 w)) i = Bool.and (decide (Nat.lt i w)) (Nat.testBit n i) := by
  by_cases h : Nat.lt i w
  · simp only [h, decide_true, Bool.true_and]
    have hpow : Nat.pow 2 w = Nat.mul (Nat.pow 2 i) (Nat.pow 2 (Nat.sub w i)) := by
      rw [← Nat.pow_add, Nat.add_comm i, Nat.sub_add_cancel (Nat.le_of_lt h)]
    have h2i : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
    have hdiv_add : Nat.add (Nat.mod n (Nat.pow 2 w)) (Nat.mul (Nat.pow 2 w) (Nat.div n (Nat.pow 2 w))) = n := by
      rw [Nat.add_comm]; exact Nat.div_add_mod n (Nat.pow 2 w)
    have hq_div : Nat.div n (Nat.pow 2 i) = Nat.add (Nat.div (Nat.mod n (Nat.pow 2 w)) (Nat.pow 2 i)) (Nat.mul (Nat.pow 2 (Nat.sub w i)) (Nat.div n (Nat.pow 2 w))) :=
      Eq.trans (Nat.congr (fun t => Nat.div t (Nat.pow 2 i)) (Eq.symm hdiv_add)) (by rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ h2i])
    have hwi : Nat.pow 2 (Nat.sub w i) = Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub w i) 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hmod_eq : Nat.mod (Nat.div n (Nat.pow 2 i)) 2 = Nat.mod (Nat.div (Nat.mod n (Nat.pow 2 w)) (Nat.pow 2 i)) 2 := by
      rw [hq_div, hwi, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    dsimp only [Nat.testBit]
    rw [hmod_eq]
  · simp only [h, decide_false, Bool.false_and]
    have hp : Nat.le (Nat.pow 2 w) (Nat.pow 2 i) := @Nat.pow_le_pow_right 2 rfl _ _ (Nat.le_of_not_lt h)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.two_pow_pos w)) hp)

theorem Nat.testBit_mul_two_pow (n s i : Nat) : Nat.testBit (Nat.mul n (Nat.pow 2 s)) i = Bool.and (Bool.not (decide (Nat.lt i s))) (Nat.testBit n (Nat.sub i s)) := by
  by_cases h : Nat.lt i s
  · simp only [h, decide_true, Bool.not_true, Bool.false_and]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hs : Nat.pow 2 s = Nat.mul (Nat.pow 2 i) (Nat.pow 2 (Nat.sub s i)) := by
      rw [← Nat.pow_add, Nat.add_comm i, Nat.sub_add_cancel (Nat.le_of_lt h)]
    have hsi : Nat.pow 2 (Nat.sub s i) = Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub s i) 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have h2i : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
    have hmul : Nat.mul n (Nat.pow 2 s) = Nat.add 0 (Nat.mul (Nat.pow 2 i) (Nat.mul n (Nat.pow 2 (Nat.sub s i)))) := by
      rw [Nat.zero_add, hs, Nat.mul_comm n, Nat.mul_assoc, Nat.mul_comm (Nat.pow 2 (Nat.sub s i)) n]
    have hmod0 : Nat.mod (Nat.div (Nat.mul n (Nat.pow 2 s)) (Nat.pow 2 i)) 2 = 0 := by
      rw [hmul, Nat.add_mul_div_left _ _ h2i, Nat.zero_add, hsi, Nat.mul_comm n, Nat.mul_assoc]
      omega
    dsimp only [Nat.testBit]
    rw [hmod0]
  · simp only [h, decide_false, Bool.not_false, Bool.true_and]
    have hi : Nat.pow 2 i = Nat.mul (Nat.pow 2 s) (Nat.pow 2 (Nat.sub i s)) := by
      rw [← Nat.pow_add, Nat.add_comm s, Nat.sub_add_cancel (Nat.le_of_not_lt h)]
    have h2s : Nat.lt 0 (Nat.pow 2 s) := Nat.two_pow_pos s
    have hdiv_eq : Nat.div (Nat.mul n (Nat.pow 2 s)) (Nat.pow 2 i) = Nat.div n (Nat.pow 2 (Nat.sub i s)) := by
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.mul_comm n (Nat.pow 2 s)]
      have h0 : Nat.div (Nat.add 0 (Nat.mul (Nat.pow 2 s) n)) (Nat.pow 2 s) = n := by
        rw [Nat.add_mul_div_left _ _ h2s, Nat.zero_add]; try rfl
      rw [Nat.zero_add] at h0
      rw [h0]
    dsimp only [Nat.testBit]
    rw [hdiv_eq]

theorem BitVec.getLsbD_shiftLeft {w : Nat} {x : BitVec w} {s i : Nat} :
    (BitVec.shiftLeft x s).getLsbD i = Bool.and (decide (Nat.lt i w)) (Bool.and (Bool.not (decide (Nat.lt i s))) (x.getLsbD (Nat.sub i s))) := by
  dsimp only [BitVec.getLsbD]
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]

theorem BitVec.msb_eq_decide_lt {w : Nat} {x : BitVec w} (hw : Nat.lt 0 w) :
    x.msb = decide (Nat.le (Nat.pow 2 (Nat.sub w 1)) x.toNat) := by
  dsimp only [BitVec.msb, BitVec.getLsbD]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpw : Nat.pow 2 w = Nat.mul 2 (Nat.pow 2 (Nat.sub w 1)) := by rw [← Nat.pow_succ']; congr 1; omega
  have hx : Nat.lt x.toNat (Nat.pow 2 w) := x.isLt
  have h2w1 : Nat.lt 0 (Nat.pow 2 (Nat.sub w 1)) := Nat.two_pow_pos (Nat.sub w 1)
  by_cases h : Nat.le (Nat.pow 2 (Nat.sub w 1)) x.toNat
  · simp only [h, decide_true]
    have hq1 : Nat.le 1 (Nat.div x.toNat (Nat.pow 2 (Nat.sub w 1))) := Nat.le_div_of_mul_le h2w1 (by rw [Nat.mul_one]; exact h)
    have hq2 : Nat.lt (Nat.div x.toNat (Nat.pow 2 (Nat.sub w 1))) 2 := Nat.div_lt_of_lt_mul h2w1 (by rw [Nat.mul_comm, ← hpw]; exact hx)
    have hq : Nat.div x.toNat (Nat.pow 2 (Nat.sub w 1)) = 1 := by omega
    rw [hq]; try rfl
  · simp only [h, decide_false]
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_le h)]; try rfl

theorem BitVec.getLsbD_sshiftRight {w : Nat} {x : BitVec w} {s i : Nat} :
    (x.sshiftRight s).getLsbD i = Bool.and (Bool.not (decide (Nat.le w i))) (if Nat.lt (Nat.add s i) w then x.getLsbD (Nat.add s i) else x.msb) := by
  by_cases hwi : Nat.le w i
  · simp only [hwi, decide_true, Bool.not_true, Bool.false_and]
    have hp : Nat.le (Nat.pow 2 w) (Nat.pow 2 i) := @Nat.pow_le_pow_right 2 rfl _ _ hwi
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (x.sshiftRight s).isLt hp)
  · simp only [hwi, decide_false, Bool.not_false, Bool.true_and]
    have hiw : Nat.lt i w := Nat.lt_of_not_le hwi
    have hw : Nat.lt 0 w := by omega
    have hpw : Nat.pow 2 w = Nat.mul 2 (Nat.pow 2 (Nat.sub w 1)) := by rw [← Nat.pow_succ']; congr 1; omega
    have h2s : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 s)) := Nat.two_pow_pos s
    have h2w : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 w)) := Nat.two_pow_pos w
    have hmsb : x.msb = decide (Nat.le (Nat.pow 2 (Nat.sub w 1)) x.toNat) := BitVec.msb_eq_decide_lt hw
    have hto : (x.sshiftRight s).toInt = Int.div x.toInt (Int.ofNat (Nat.pow 2 s)) := BitVec.toInt_sshiftRight
    dsimp only [BitVec.sshiftRight, BitVec.getLsbD]
    rw [BitVec.toNat_ofInt, Int.shiftRight_eq_div_pow]
    by_cases hsign : Nat.lt (Nat.mul 2 x.toNat) (Nat.pow 2 w)
    · have hmsbf : x.msb = false := by
        rw [hmsb]
        have hn : ¬ Nat.le (Nat.pow 2 (Nat.sub w 1)) x.toNat := by omega
        exact Iff.mpr decide_eq_false_iff_not hn
      have hti : x.toInt = Int.ofNat x.toNat := by dsimp only [BitVec.toInt]; rw [if_pos hsign]
      rw [hti]
      have hd : Int.div (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 s)) = Int.ofNat (Nat.div x.toNat (Nat.pow 2 s)) := rfl
      rw [hd]
      have hxlt : Nat.lt x.toNat (Nat.pow 2 w) := x.isLt
      have hqlt : Nat.lt (Nat.div x.toNat (Nat.pow 2 s)) (Nat.pow 2 w) := by
        have h1 : Nat.le 1 (Nat.pow 2 s) := Nat.two_pow_pos s
        have hm : Nat.le (Nat.div x.toNat (Nat.pow 2 s)) x.toNat := by
          have h2 := Nat.mul_le_mul_right (Nat.div x.toNat (Nat.pow 2 s)) h1
          rw [Nat.one_mul] at h2; exact Nat.le_trans h2 (Nat.div_mul_le x.toNat (Nat.pow 2 s))
        exact Nat.lt_of_le_of_lt hm hxlt
      have hmod_eq : Int.mod (Int.ofNat (Nat.div x.toNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)) = Int.ofNat (Nat.div x.toNat (Nat.pow 2 s)) :=
        Int.emod_eq_self_of_bounds (by omega) (by omega)
      rw [hmod_eq, Int.toNat_natCast]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      split
      · rfl
      · next hge =>
        rw [hmsbf]
        have hp : Nat.le (Nat.pow 2 w) (Nat.pow 2 (Nat.add s i)) := @Nat.pow_le_pow_right 2 rfl _ _ (Nat.le_of_not_lt hge)
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hxlt hp)]; try rfl
    · have hmsbt : x.msb = true := by
        rw [hmsb]
        have hp : Nat.le (Nat.pow 2 (Nat.sub w 1)) x.toNat := by omega
        exact Iff.mpr decide_eq_true_eq hp
      have hti : x.toInt = Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w)) := by dsimp only [BitVec.toInt]; rw [if_neg hsign]
      have hxlt : Nat.lt x.toNat (Nat.pow 2 w) := x.isLt
      have hneg : Int.lt x.toInt (Int.ofNat 0) := by omega
      have hq_lo : Int.le (Int.neg (Int.ofNat (Nat.pow 2 w))) (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) := by
        have h1 := BitVec.le_toInt (x.sshiftRight s)
        rw [hto] at h1
        omega
      have hq_hi : Int.lt (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat 0) := by
        have h0 : Int.lt x.toInt (Int.mul (Int.ofNat 0) (Int.ofNat (Nat.pow 2 s))) := by omega
        exact Int.ediv_lt_of_lt_mul h2s h0
      rw [Int.emod_add_eq_of_neg hq_lo hq_hi]
      split
      · next hsi =>
        have hpow_ws : Nat.pow 2 w = Nat.mul (Nat.pow 2 s) (Nat.pow 2 (Nat.sub w s)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hq_eq : Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)) = Int.ofNat (Nat.add (Nat.div x.toNat (Nat.pow 2 s)) (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub w s)))) := by
          have h2s_n : Nat.lt 0 (Nat.pow 2 s) := Nat.two_pow_pos s
          have hle_ws : Nat.le (Nat.pow 2 (Nat.sub w s)) (Nat.pow 2 w) := @Nat.pow_le_pow_right 2 rfl (Nat.sub w s) w (by omega)
          have hd_i : Int.div (Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 s)) = Int.sub (Int.ofNat (Nat.div x.toNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 (Nat.sub w s))) := by
            have he : Int.add (Int.mul (Int.ofNat (Nat.pow 2 s)) (Int.sub (Int.ofNat (Nat.div x.toNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 (Nat.sub w s))))) (Int.ofNat (Nat.mod x.toNat (Nat.pow 2 s))) = Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w)) := by
              have hdm : Nat.add (Nat.mul (Nat.pow 2 s) (Nat.div x.toNat (Nat.pow 2 s))) (Nat.mod x.toNat (Nat.pow 2 s)) = x.toNat := Nat.div_add_mod x.toNat (Nat.pow 2 s)
              have hdm_i : Int.add (Int.mul (Int.ofNat (Nat.pow 2 s)) (Int.ofNat (Nat.div x.toNat (Nat.pow 2 s)))) (Int.ofNat (Nat.mod x.toNat (Nat.pow 2 s))) = Int.ofNat x.toNat := congrArg Int.ofNat hdm
              have hpw_i : Int.ofNat (Nat.pow 2 w) = Int.mul (Int.ofNat (Nat.pow 2 s)) (Int.ofNat (Nat.pow 2 (Nat.sub w s))) := congrArg Int.ofNat hpow_ws
              rw [Int.mul_sub, ← hpw_i]; omega
            have hrm : Nat.lt (Nat.mod x.toNat (Nat.pow 2 s)) (Nat.pow 2 s) := Nat.mod_lt x.toNat h2s_n
            have h1 : Int.le (Int.sub (Int.ofNat (Nat.div x.toNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 (Nat.sub w s)))) (Int.div (Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 s))) := by
              apply Int.le_ediv_of_mul_le_nat h2s_n; omega
            have h2 : Int.lt (Int.div (Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 s))) (Int.add (Int.sub (Int.ofNat (Nat.div x.toNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 (Nat.sub w s)))) (Int.ofNat 1)) := by
              apply Int.ediv_lt_of_lt_mul h2s; rw [Int.add_mul, Int.one_mul, Int.mul_comm _ (Int.ofNat (Nat.pow 2 s))]; omega
            omega
          rw [hti, hd_i]; omega
        rw [hq_eq, Int.toNat_natCast]
        have hsub_div : Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub w s)) = Nat.mul (Nat.pow 2 i) (Nat.mul 2 (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub w i) 1)) (Nat.pow 2 (Nat.sub (Nat.sub (Nat.sub w s) i) 1)))) := by
          have ha : Nat.pow 2 w = Nat.mul (Nat.pow 2 i) (Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub w i) 1))) := by
            rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
          have hb : Nat.pow 2 (Nat.sub w s) = Nat.mul (Nat.pow 2 i) (Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub (Nat.sub w s) i) 1))) := by
            rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
          rw [Nat.mul_sub, Nat.mul_sub, ← ha, ← hb]
        have h2i_n : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
        have hmod_eq : Nat.mod (Nat.div (Nat.add (Nat.div x.toNat (Nat.pow 2 s)) (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub w s)))) (Nat.pow 2 i)) 2 = Nat.mod (Nat.div x.toNat (Nat.pow 2 (Nat.add s i))) 2 := by
          rw [hsub_div, Nat.add_mul_div_left _ _ h2i_n, Nat.add_mul_mod_self_left, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        dsimp only [Nat.testBit]
        rw [hmod_eq]
      · next hge =>
        rw [hmsbt]
        have h2s_n : Nat.lt 0 (Nat.pow 2 s) := Nat.two_pow_pos s
        have hq_ge : Int.le (Int.neg (Int.ofNat (Nat.pow 2 i))) (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) := by
          apply Int.le_ediv_of_mul_le_nat h2s_n
          have hp : Nat.le (Nat.pow 2 w) (Nat.mul (Nat.pow 2 i) (Nat.pow 2 s)) := by
            rw [← Nat.pow_add]; exact @Nat.pow_le_pow_right 2 rfl w (Nat.add i s) (by omega)
          have hpi : Int.le (Int.ofNat (Nat.pow 2 w)) (Int.mul (Int.ofNat (Nat.pow 2 i)) (Int.ofNat (Nat.pow 2 s))) := hp
          rw [Int.mul_neg, Int.mul_comm]; omega
        have h2i_n : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
        have hq_nat : Nat.le (Nat.sub (Nat.pow 2 w) (Nat.pow 2 i)) (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) := by omega
        have hq_lt : Nat.lt (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) (Nat.pow 2 w) := by omega
        have hpow_wi : Nat.pow 2 w = Nat.mul (Nat.pow 2 i) (Nat.pow 2 (Nat.sub w i)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hge1 : Nat.le 1 (Nat.pow 2 (Nat.sub w i)) := Nat.two_pow_pos (Nat.sub w i)
        have hlo_eq : Nat.mul (Nat.pow 2 i) (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) = Nat.sub (Nat.pow 2 w) (Nat.pow 2 i) := by
          rw [Nat.mul_sub, Nat.mul_one, ← hpow_wi]
        have hlo_m : Nat.le (Nat.mul (Nat.pow 2 i) (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1)) (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) :=
          Nat.le_trans (Nat.le_of_eq hlo_eq) hq_nat
        have hlo_div : Nat.le (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) (Nat.div (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) (Nat.pow 2 i)) :=
          Nat.le_div_of_mul_le h2i_n hlo_m
        have hhi_m : Nat.lt (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) (Nat.mul (Nat.pow 2 i) (Nat.pow 2 (Nat.sub w i))) :=
          Nat.lt_of_lt_of_le hq_lt (Nat.le_of_eq hpow_wi)
        have hhi_div : Nat.lt (Nat.div (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) (Nat.pow 2 i)) (Nat.pow 2 (Nat.sub w i)) :=
          Nat.div_lt_of_lt_mul h2i_n hhi_m
        have hdiv_eq : Nat.div (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) (Nat.pow 2 i) = Nat.sub (Nat.pow 2 (Nat.sub w i)) 1 := by omega
        have hge2 : Nat.le 2 (Nat.pow 2 (Nat.sub w i)) := @Nat.pow_le_pow_right 2 rfl 1 (Nat.sub w i) (by omega)
        have heven : Nat.mod (Nat.pow 2 (Nat.sub w i)) 2 = 0 := by
          have he : Nat.pow 2 (Nat.sub w i) = Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub w i) 1)) := by
            rw [← Nat.pow_succ']
            congr 1
            omega
          omega
        have hodd : Nat.mod (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) 2 = 1 := by omega
        have hmod1 : Nat.mod (Nat.div (Int.toNat (Int.add (Int.div x.toInt (Int.ofNat (Nat.pow 2 s))) (Int.ofNat (Nat.pow 2 w)))) (Nat.pow 2 i)) 2 = 1 :=
          Eq.trans (Nat.congr (fun t => Nat.mod t 2) hdiv_eq) hodd
        dsimp only [Nat.testBit]
        rw [hmod1]
