-- lean_front/prelude/bv.lean
-- 0-Axiom Constructive `BitVec` Theorem Library (`toNat`, `toInt`, `getLsbD`, `msb`, shifts, bitwise).
-- Loaded lazily via `Elaborator.ensure_bv_prelude()` (0ms overhead for non-BitVec files; axioms = []).

theorem BitVec.toNat_ofNat {w n : Nat} : (BitVec.ofNat w n).toNat = Nat.mod n (Nat.pow 2 w) := by
  dsimp only [BitVec.ofNat, BitVec.toNat]
  have hlt : Nat.lt (Nat.mod n (Nat.pow 2 w)) (Nat.pow 2 w) := Nat.mod_lt n (Nat.two_pow_pos w)
  have hd : dite (Nat.lt (Nat.mod n (Nat.pow 2 w)) (Nat.pow 2 w)) (fun h => BitVec.mk (Nat.mod n (Nat.pow 2 w)) h) (fun _ => BitVec.mk 0 (Nat.two_pow_pos w)) = BitVec.mk (Nat.mod n (Nat.pow 2 w)) hlt := dif_pos hlt
  rw [hd]; try rfl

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
  cases i with
  | ofNat n =>
    change (BitVec.ofNat w n).toNat = Int.toNat (Int.mod (Int.ofNat n) (Int.ofNat (Nat.pow 2 w)))
    rw [BitVec.toNat_ofNat]
    have hq : Int.div (Int.ofNat n) (Int.ofNat (Nat.pow 2 w)) = Int.ofNat (Nat.div n (Nat.pow 2 w)) := rfl
    have hm : Int.mul (Int.ofNat (Nat.pow 2 w)) (Int.ofNat (Nat.div n (Nat.pow 2 w))) = Int.ofNat (Nat.mul (Nat.pow 2 w) (Nat.div n (Nat.pow 2 w))) := rfl
    have hdm := Int.ediv_add_emod (Int.ofNat n) (Int.ofNat (Nat.pow 2 w))
    have hndm := Nat.div_add_mod n (Nat.pow 2 w)
    have hp : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 w)) := Nat.two_pow_pos w
    have hnn : Int.le (Int.ofNat 0) (Int.mod (Int.ofNat n) (Int.ofNat (Nat.pow 2 w))) := Int.emod_nonneg_nat (Int.ofNat n) hp
    rw [hq, hm] at hdm
    omega
  | negSucc n =>
    change (BitVec.ofNat w (Int.toNat (Int.mod (Int.negSucc n) (Int.ofNat (Nat.pow 2 w))))).toNat = Int.toNat (Int.mod (Int.negSucc n) (Int.ofNat (Nat.pow 2 w)))
    rw [BitVec.toNat_ofNat]
    have hp : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 w)) := Nat.two_pow_pos w
    have hnn : Int.le (Int.ofNat 0) (Int.mod (Int.negSucc n) (Int.ofNat (Nat.pow 2 w))) := Int.emod_nonneg_nat (Int.negSucc n) hp
    have hlt : Int.lt (Int.mod (Int.negSucc n) (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 w)) := Int.emod_lt (Int.negSucc n) hp
    have hnat : Nat.lt (Int.toNat (Int.mod (Int.negSucc n) (Int.ofNat (Nat.pow 2 w)))) (Nat.pow 2 w) := by omega
    exact Nat.mod_eq_of_lt hnat

theorem BitVec.toInt_eq_toNat_cond {w : Nat} (x : BitVec w) :
    x.toInt = if Nat.lt (Nat.mul 2 x.toNat) (Nat.pow 2 w) then Int.ofNat x.toNat else Int.sub (Int.ofNat x.toNat) (Int.ofNat (Nat.pow 2 w)) := rfl

theorem BitVec.le_toInt {w : Nat} (x : BitVec w) : Int.le (Int.neg (Int.pow (Int.ofNat 2) (Nat.sub w 1))) x.toInt := by
  rw [Int.pow_ofNat_eq]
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

theorem BitVec.toInt_lt {w : Nat} {x : BitVec w} : Int.lt x.toInt (Int.pow (Int.ofNat 2) (Nat.sub w 1)) := by
  rw [Int.pow_ofNat_eq]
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

theorem Int.mul_ediv_add_emod (a b : Int) : Int.add (Int.mul b (Int.div a b)) (Int.mod a b) = a :=
  Int.ediv_add_emod a b

private theorem Int.mul_emod_ofNat (a : Int) (n : Nat) :
    Int.mod (Int.mul a (Int.ofNat n)) (Int.ofNat n) = Int.ofNat 0 := by
  cases n with
  | zero => rw [Int.mul_zero]
  | succ k =>
    have hk : Nat.lt 0 (Nat.succ k) := Nat.succ_le_succ (Nat.zero_le k)
    have hdm := Int.ediv_add_emod (Int.mul a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k))
    have hr0 := Int.emod_nonneg_nat (Int.mul a (Int.ofNat (Nat.succ k))) hk
    have hrl := Int.emod_lt (Int.mul a (Int.ofNat (Nat.succ k))) hk
    have hsub : Int.mul (Int.ofNat (Nat.succ k)) (Int.sub a (Int.div (Int.mul a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k)))) = Int.mod (Int.mul a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k)) := by
      rw [Int.mul_sub, Int.mul_comm (Int.ofNat (Nat.succ k)) a]; omega
    cases hd : Int.sub a (Int.div (Int.mul a (Int.ofNat (Nat.succ k))) (Int.ofNat (Nat.succ k))) with
    | ofNat m =>
      rw [hd] at hsub
      cases m with
      | zero => rw [Int.mul_zero] at hsub; exact Eq.symm hsub
      | succ m' =>
        have hge : Int.le (Int.ofNat (Nat.succ k)) (Int.mul (Int.ofNat (Nat.succ k)) (Int.ofNat (Nat.succ m'))) := by
          have hm1 : Int.le (Int.ofNat 1) (Int.ofNat (Nat.succ m')) := by omega
          have hmul := Int.mul_le_mul_ofNat_left (Nat.succ k) hm1
          rw [Int.mul_one] at hmul; exact hmul
        omega
    | negSucc m =>
      rw [hd] at hsub
      have hlt0 : Int.lt (Int.mul (Int.ofNat (Nat.succ k)) (Int.negSucc m)) (Int.ofNat 0) := by
        have hm1 : Int.lt (Int.negSucc m) (Int.ofNat 0) := by omega
        have hmul := Int.mul_lt_mul_ofNat_left hk hm1
        rw [Int.mul_zero] at hmul; exact hmul
      omega

theorem Int.mul_emod_left (a b : Int) : Int.mod (Int.mul a b) b = Int.ofNat 0 := by
  cases b with
  | ofNat n => exact Int.mul_emod_ofNat a n
  | negSucc k =>
    rw [Int.mod_negSucc]
    have hneg : Int.mul a (Int.negSucc k) = Int.mul (Int.neg a) (Int.ofNat (Nat.succ k)) := by
      have hs : Int.negSucc k = Int.neg (Int.ofNat (Nat.succ k)) := rfl
      rw [hs, Int.mul_neg, Int.neg_mul]
    rw [hneg]
    exact Int.mul_emod_ofNat (Int.neg a) (Nat.succ k)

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

theorem Int.mul_le_mul_of_nonneg_right {a b c : Int} (h : Int.le a b) (hc : Int.le (Int.ofNat 0) c) :
    Int.le (Int.mul a c) (Int.mul b c) := by
  cases c with
  | ofNat w =>
    rw [Int.mul_comm a (Int.ofNat w), Int.mul_comm b (Int.ofNat w)]
    exact Int.mul_le_mul_ofNat_left w h
  | negSucc k => exfalso; omega

theorem Int.mul_le_mul_of_nonneg_left {a b c : Int} (h : Int.le a b) (hc : Int.le (Int.ofNat 0) c) :
    Int.le (Int.mul c a) (Int.mul c b) := by
  rw [Int.mul_comm c a, Int.mul_comm c b]
  exact Int.mul_le_mul_of_nonneg_right h hc

theorem BitVec.sshiftRight_eq {n : Nat} {x : BitVec n} {i : Nat} :
    x.sshiftRight i = BitVec.ofInt n (Int.shiftRight x.toInt i) := rfl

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

theorem BitVec.toNat_and {w : Nat} (x y : BitVec w) : (BitVec.and x y).toNat = Nat.land x.toNat y.toNat := by
  dsimp only [BitVec.and]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow x.toNat y.isLt)

theorem BitVec.toNat_or {w : Nat} (x y : BitVec w) : (BitVec.or x y).toNat = Nat.lor x.toNat y.toNat := by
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

theorem BitVec.toNat_add {w : Nat} {x y : BitVec w} :
    (BitVec.add x y).toNat = Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w) :=
  BitVec.toNat_ofNat

theorem BitVec.toNat_mul {w : Nat} {x y : BitVec w} :
    (BitVec.mul x y).toNat = Nat.mod (Nat.mul x.toNat y.toNat) (Nat.pow 2 w) :=
  BitVec.toNat_ofNat

theorem BitVec.toNat_sub {w : Nat} {x y : BitVec w} :
    (BitVec.sub x y).toNat = Nat.mod (Nat.sub (Nat.add x.toNat (Nat.pow 2 w)) y.toNat) (Nat.pow 2 w) :=
  BitVec.toNat_ofNat

theorem BitVec.toNat_neg {w : Nat} {x : BitVec w} :
    (BitVec.neg x).toNat = Nat.mod (Nat.sub (Nat.pow 2 w) x.toNat) (Nat.pow 2 w) :=
  BitVec.toNat_ofNat

theorem BitVec.toNat_not {w : Nat} {x : BitVec w} :
    (BitVec.not x).toNat = Nat.sub (Nat.sub (Nat.pow 2 w) 1) x.toNat := by
  dsimp only [BitVec.not]
  rw [BitVec.toNat_ofNat]
  have hx := x.isLt
  exact Nat.mod_eq_of_lt (by omega)

def BitVec.truncate {w : Nat} (v : Nat) (x : BitVec w) : BitVec v :=
  BitVec.ofNat v x.toNat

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
    have hz : Int.div (Int.ofNat 0) (Int.ofNat (Nat.pow 2 s)) = Int.ofNat 0 :=
      congrArg Int.ofNat (Nat.zero_div (Nat.pow 2 s))
    rw [hz]; try rfl
  | succ k =>
    intro x
    have hlo : Int.le (Int.neg (Int.ofNat (Nat.pow 2 k))) x.toInt := by
      have h := BitVec.le_toInt x; rw [Int.pow_ofNat_eq] at h; exact h
    have hhi : Int.lt x.toInt (Int.ofNat (Nat.pow 2 k)) := by
      have h : Int.lt x.toInt (Int.pow (Int.ofNat 2) (Nat.sub (Nat.succ k) 1)) := BitVec.toInt_lt
      rw [Int.pow_ofNat_eq] at h; exact h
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
  rw [BitVec.toNat_ofNat, Nat.zero_mod]
  exact Nat.testBit_zero i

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
      rw [hmul, Nat.add_mul_div_left _ _ h2i, Nat.zero_div, Nat.zero_add, hsi, Nat.mul_comm n, Nat.mul_assoc]
      omega
    dsimp only [Nat.testBit]
    rw [hmod0]; try rfl
  · simp only [h, decide_false, Bool.not_false, Bool.true_and]
    have hi : Nat.pow 2 i = Nat.mul (Nat.pow 2 s) (Nat.pow 2 (Nat.sub i s)) := by
      rw [← Nat.pow_add, Nat.add_comm s, Nat.sub_add_cancel (Nat.le_of_not_lt h)]
    have h2s : Nat.lt 0 (Nat.pow 2 s) := Nat.two_pow_pos s
    have hdiv_eq : Nat.div (Nat.mul n (Nat.pow 2 s)) (Nat.pow 2 i) = Nat.div n (Nat.pow 2 (Nat.sub i s)) := by
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.mul_comm n (Nat.pow 2 s)]
      have h0 : Nat.div (Nat.add 0 (Nat.mul (Nat.pow 2 s) n)) (Nat.pow 2 s) = n := by
        rw [Nat.add_mul_div_left _ _ h2s, Nat.zero_div, Nat.zero_add]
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
    have hq2 : Nat.lt (Nat.div x.toNat (Nat.pow 2 (Nat.sub w 1))) 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpw]; exact hx)
    have hq : Nat.div x.toNat (Nat.pow 2 (Nat.sub w 1)) = 1 := by omega
    rw [hq]; try rfl
  · simp only [h, decide_false]
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_le h)]; try rfl

theorem Nat.testBit_div_two_pow {n : Nat} (x i : Nat) :
    Nat.testBit (Nat.div x (Nat.pow 2 n)) i = Nat.testBit x (Nat.add i n) := by
  dsimp only [Nat.testBit]
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm (Nat.pow 2 n) (Nat.pow 2 i), ← Nat.pow_add]

theorem Nat.testBit_shiftLeft {i j : Nat} (x : Nat) :
    Nat.testBit (Nat.shl x i) j = Bool.and (decide (Nat.le i j)) (Nat.testBit x (Nat.sub j i)) := by
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  by_cases h : Nat.le i j
  · have hnt : ¬ (Nat.lt j i) := Nat.not_lt_of_ge h
    simp [h, hnt]
  · have hlt : Nat.lt j i := Nat.lt_of_not_le h
    simp [h, hlt]

theorem BitVec.ushiftRight_eq {w : Nat} (x : BitVec w) (s : Nat) :
    x >>> s = BitVec.ushiftRight x s := rfl

theorem BitVec.getLsbD_ushiftRight {w : Nat} {x : BitVec w} {s i : Nat} :
    (BitVec.ushiftRight x s).getLsbD i = x.getLsbD (Nat.add s i) := by
  dsimp only [BitVec.getLsbD]
  rw [BitVec.toNat_ushiftRight]
  dsimp only [Nat.shr]
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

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
        rw [Int.pow_ofNat_eq, hto] at h1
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
          Nat.div_lt_of_lt_mul hhi_m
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
        rw [hmod1]; try rfl

theorem BitVec.getLsbD_xor {w : Nat} {x y : BitVec w} {i : Nat} :
    (BitVec.xor x y).getLsbD i = Bool.xor (x.getLsbD i) (y.getLsbD i) := by
  dsimp only [BitVec.getLsbD, BitVec.xor]
  rw [BitVec.toNat_ofNat]
  by_cases h : Nat.lt i w
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_xor]
    simp [h]
  · have hle : Nat.le w i := Nat.le_of_not_lt h
    have hp : Nat.le (Nat.pow 2 w) (Nat.pow 2 i) := @Nat.pow_le_pow_right 2 rfl _ _ hle
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) hp)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hp)]

theorem BitVec.getLsbD_not {w : Nat} {x : BitVec w} {i : Nat} :
    (BitVec.not x).getLsbD i = Bool.and (decide (Nat.lt i w)) (Bool.not (x.getLsbD i)) := by
  dsimp only [BitVec.getLsbD, BitVec.not]
  rw [BitVec.toNat_ofNat]
  have hx : Nat.lt x.toNat (Nat.pow 2 w) := x.isLt
  have hsub_lt : Nat.lt (Nat.sub (Nat.sub (Nat.pow 2 w) 1) x.toNat) (Nat.pow 2 w) := by omega
  rw [Nat.mod_eq_of_lt hsub_lt]
  by_cases h : Nat.lt i w
  · simp only [h, decide_true, Bool.true_and]
    have h2i : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
    have h2wi : Nat.le 2 (Nat.pow 2 (Nat.sub w i)) := @Nat.pow_le_pow_right 2 rfl 1 (Nat.sub w i) (by omega)
    have hpow : Nat.pow 2 w = Nat.mul (Nat.pow 2 i) (Nat.pow 2 (Nat.sub w i)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdm : Nat.add (Nat.mul (Nat.pow 2 i) (Nat.div x.toNat (Nat.pow 2 i))) (Nat.mod x.toNat (Nat.pow 2 i)) = x.toNat :=
      Nat.div_add_mod x.toNat (Nat.pow 2 i)
    have hr : Nat.lt (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.pow 2 i) := Nat.mod_lt x.toNat h2i
    have hq_lt : Nat.lt (Nat.div x.toNat (Nat.pow 2 i)) (Nat.pow 2 (Nat.sub w i)) := by
      apply Nat.div_lt_of_lt_mul; rw [← hpow]; exact hx
    have hq_le : Nat.le (Nat.add (Nat.mul (Nat.pow 2 i) (Nat.div x.toNat (Nat.pow 2 i))) (Nat.pow 2 i)) (Nat.pow 2 w) := by
      have h1 : Nat.le (Nat.mul (Nat.pow 2 i) (Nat.succ (Nat.div x.toNat (Nat.pow 2 i)))) (Nat.mul (Nat.pow 2 i) (Nat.pow 2 (Nat.sub w i))) :=
        Nat.mul_le_mul_left (Nat.pow 2 i) hq_lt
      rw [← hpow] at h1
      exact h1
    have hcomp : Nat.sub (Nat.sub (Nat.pow 2 w) 1) x.toNat =
        Nat.add (Nat.sub (Nat.sub (Nat.pow 2 i) 1) (Nat.mod x.toNat (Nat.pow 2 i)))
                (Nat.mul (Nat.pow 2 i) (Nat.sub (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) (Nat.div x.toNat (Nat.pow 2 i)))) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, ← hpow]
      omega
    have hrem_lt : Nat.lt (Nat.sub (Nat.sub (Nat.pow 2 i) 1) (Nat.mod x.toNat (Nat.pow 2 i))) (Nat.pow 2 i) := by omega
    have hdiv : Nat.div (Nat.sub (Nat.sub (Nat.pow 2 w) 1) x.toNat) (Nat.pow 2 i) =
        Nat.sub (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) (Nat.div x.toNat (Nat.pow 2 i)) := by
      rw [hcomp, Nat.add_mul_div_left _ _ h2i, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    have heven : Nat.mod (Nat.pow 2 (Nat.sub w i)) 2 = 0 := by
      have he : Nat.pow 2 (Nat.sub w i) = Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub w i) 1)) := by
        rw [← Nat.pow_succ']; congr 1; omega
      omega
    dsimp only [Nat.testBit]
    rw [hdiv]
    by_cases hbit : Nat.mod (Nat.div x.toNat (Nat.pow 2 i)) 2 = 1
    · have h0 : Nat.mod (Nat.sub (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) (Nat.div x.toNat (Nat.pow 2 i))) 2 = 0 := by omega
      rw [hbit, h0]; try rfl
    · have h1 : Nat.mod (Nat.sub (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) (Nat.div x.toNat (Nat.pow 2 i))) 2 = 1 := by omega
      rw [h1]
      have h0 : Nat.mod (Nat.div x.toNat (Nat.pow 2 i)) 2 = 0 := by omega
      rw [h0]; try rfl
  · simp only [h, decide_false, Bool.false_and]
    have hle : Nat.le w i := Nat.le_of_not_lt h
    have hp : Nat.le (Nat.pow 2 w) (Nat.pow 2 i) := @Nat.pow_le_pow_right 2 rfl _ _ hle
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsub_lt hp)

theorem Int.emod_eq_of_exists_mul {a r : Int} {m : Nat} (q : Int) (hm : Nat.lt 0 m)
    (hr0 : Int.le (Int.ofNat 0) r) (hrm : Int.lt r (Int.ofNat m))
    (heq : a = Int.add (Int.mul (Int.ofNat m) q) r) : Int.mod a (Int.ofNat m) = r := by
  have hq1 : Int.le q (Int.div a (Int.ofNat m)) := Int.le_ediv_of_mul_le_nat hm (by omega)
  have hm_i : Int.lt (Int.ofNat 0) (Int.ofNat m) := hm
  have hq2 : Int.lt (Int.div a (Int.ofNat m)) (Int.add q (Int.ofNat 1)) := by
    apply Int.ediv_lt_of_lt_mul hm_i
    rw [Int.add_mul, Int.one_mul, Int.mul_comm q (Int.ofNat m)]
    omega
  have hq : Int.div a (Int.ofNat m) = q := by omega
  have hdm := Int.ediv_add_emod a (Int.ofNat m)
  rw [hq] at hdm
  omega

theorem BitVec.ofInt_neg {w : Nat} {x : Int} : BitVec.ofInt w (Int.neg x) = BitVec.neg (BitVec.ofInt w x) := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.neg]
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hm : Nat.lt 0 (Nat.pow 2 w) := Nat.two_pow_pos w
  have hm_i : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 w)) := hm
  have hr0 : Int.le (Int.ofNat 0) (Int.mod x (Int.ofNat (Nat.pow 2 w))) := Int.emod_nonneg_nat x hm_i
  have hrm : Int.lt (Int.mod x (Int.ofNat (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 w)) := Int.emod_lt x hm_i
  have hdm := Int.ediv_add_emod x (Int.ofNat (Nat.pow 2 w))
  by_cases hz : Int.mod x (Int.ofNat (Nat.pow 2 w)) = Int.ofNat 0
  · have hmod : Int.mod (Int.neg x) (Int.ofNat (Nat.pow 2 w)) = Int.ofNat 0 := by
      apply Int.emod_eq_of_exists_mul (Int.neg (Int.div x (Int.ofNat (Nat.pow 2 w)))) hm (by omega) (by omega)
      rw [Int.mul_neg]; omega
    rw [hmod, hz]
    change 0 = Nat.mod (Nat.sub (Nat.pow 2 w) 0) (Nat.pow 2 w)
    rw [Nat.sub_zero]
    have h1 : Nat.mod (Nat.mul (Nat.pow 2 w) 1) (Nat.pow 2 w) = 0 := Nat.mul_mod_right (Nat.pow 2 w) 1
    rw [Nat.mul_one] at h1
    rw [h1]
  · have hpos : Int.lt (Int.ofNat 0) (Int.mod x (Int.ofNat (Nat.pow 2 w))) := by omega
    have hmod : Int.mod (Int.neg x) (Int.ofNat (Nat.pow 2 w)) = Int.sub (Int.ofNat (Nat.pow 2 w)) (Int.mod x (Int.ofNat (Nat.pow 2 w))) := by
      apply Int.emod_eq_of_exists_mul (Int.sub (Int.neg (Int.div x (Int.ofNat (Nat.pow 2 w)))) (Int.ofNat 1)) hm (by omega) (by omega)
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega
    rw [hmod]
    have hlt : Nat.lt (Nat.sub (Nat.pow 2 w) (Int.toNat (Int.mod x (Int.ofNat (Nat.pow 2 w))))) (Nat.pow 2 w) := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

theorem BitVec.ofInt_add {n : Nat} (x y : Int) : BitVec.ofInt n (Int.add x y) = BitVec.add (BitVec.ofInt n x) (BitVec.ofInt n y) := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.add]
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hm : Nat.lt 0 (Nat.pow 2 n) := Nat.two_pow_pos n
  have hm_i : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 n)) := hm
  have hrx0 : Int.le (Int.ofNat 0) (Int.mod x (Int.ofNat (Nat.pow 2 n))) := Int.emod_nonneg_nat x hm_i
  have hrxm : Int.lt (Int.mod x (Int.ofNat (Nat.pow 2 n))) (Int.ofNat (Nat.pow 2 n)) := Int.emod_lt x hm_i
  have hry0 : Int.le (Int.ofNat 0) (Int.mod y (Int.ofNat (Nat.pow 2 n))) := Int.emod_nonneg_nat y hm_i
  have hrym : Int.lt (Int.mod y (Int.ofNat (Nat.pow 2 n))) (Int.ofNat (Nat.pow 2 n)) := Int.emod_lt y hm_i
  have hdmx := Int.ediv_add_emod x (Int.ofNat (Nat.pow 2 n))
  have hdmy := Int.ediv_add_emod y (Int.ofNat (Nat.pow 2 n))
  by_cases hsum : Int.lt (Int.add (Int.mod x (Int.ofNat (Nat.pow 2 n))) (Int.mod y (Int.ofNat (Nat.pow 2 n)))) (Int.ofNat (Nat.pow 2 n))
  · have hmod : Int.mod (Int.add x y) (Int.ofNat (Nat.pow 2 n)) = Int.add (Int.mod x (Int.ofNat (Nat.pow 2 n))) (Int.mod y (Int.ofNat (Nat.pow 2 n))) := by
      apply Int.emod_eq_of_exists_mul (Int.add (Int.div x (Int.ofNat (Nat.pow 2 n))) (Int.div y (Int.ofNat (Nat.pow 2 n)))) hm (by omega) hsum
      rw [Int.mul_add]; omega
    rw [hmod]
    have hlt : Nat.lt (Nat.add (Int.toNat (Int.mod x (Int.ofNat (Nat.pow 2 n)))) (Int.toNat (Int.mod y (Int.ofNat (Nat.pow 2 n))))) (Nat.pow 2 n) := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hmod : Int.mod (Int.add x y) (Int.ofNat (Nat.pow 2 n)) = Int.sub (Int.add (Int.mod x (Int.ofNat (Nat.pow 2 n))) (Int.mod y (Int.ofNat (Nat.pow 2 n)))) (Int.ofNat (Nat.pow 2 n)) := by
      apply Int.emod_eq_of_exists_mul (Int.add (Int.add (Int.div x (Int.ofNat (Nat.pow 2 n))) (Int.div y (Int.ofNat (Nat.pow 2 n)))) (Int.ofNat 1)) hm (by omega) (by omega)
      rw [Int.mul_add, Int.mul_add, Int.mul_one]; omega
    rw [hmod]
    have hge : Nat.le (Nat.pow 2 n) (Nat.add (Int.toNat (Int.mod x (Int.ofNat (Nat.pow 2 n)))) (Int.toNat (Int.mod y (Int.ofNat (Nat.pow 2 n))))) := by omega
    have hsub_lt : Nat.lt (Nat.sub (Nat.add (Int.toNat (Int.mod x (Int.ofNat (Nat.pow 2 n)))) (Int.toNat (Int.mod y (Int.ofNat (Nat.pow 2 n))))) (Nat.pow 2 n)) (Nat.pow 2 n) := by omega
    have hrew : Nat.add (Int.toNat (Int.mod x (Int.ofNat (Nat.pow 2 n)))) (Int.toNat (Int.mod y (Int.ofNat (Nat.pow 2 n)))) =
        Nat.add (Nat.sub (Nat.add (Int.toNat (Int.mod x (Int.ofNat (Nat.pow 2 n)))) (Int.toNat (Int.mod y (Int.ofNat (Nat.pow 2 n))))) (Nat.pow 2 n)) (Nat.mul (Nat.pow 2 n) 1) := by
      rw [Nat.mul_one, Nat.sub_add_cancel hge]
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]; omega

theorem BitVec.sub_eq_add_neg {w : Nat} (a b : BitVec w) : BitVec.sub a b = BitVec.add a (BitVec.neg b) := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.sub, BitVec.add, BitVec.neg]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hb := b.isLt
  by_cases hb0 : b.toNat = 0
  · rw [hb0, Nat.sub_zero, Nat.sub_zero]
    have h1m : Nat.mod (Nat.mul (Nat.pow 2 w) 1) (Nat.pow 2 w) = 0 := Nat.mul_mod_right (Nat.pow 2 w) 1
    rw [Nat.mul_one] at h1m
    rw [h1m, Nat.add_zero]
    have h2m : Nat.add a.toNat (Nat.pow 2 w) = Nat.add a.toNat (Nat.mul (Nat.pow 2 w) 1) := by rw [Nat.mul_one]
    rw [h2m, Nat.add_mul_mod_self_left]
  · have hlt : Nat.lt (Nat.sub (Nat.pow 2 w) b.toNat) (Nat.pow 2 w) := by omega
    rw [Nat.mod_eq_of_lt hlt]
    congr 1; omega

theorem BitVec.ofInt_sub {w : Nat} {x y : Int} : BitVec.ofInt w (Int.sub x y) = BitVec.sub (BitVec.ofInt w x) (BitVec.ofInt w y) := by
  have h1 : Int.sub x y = Int.add x (Int.neg y) := rfl
  rw [h1, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem BitVec.getLsbD_ofNat {w n i : Nat} :
    (BitVec.ofNat w n).getLsbD i = Bool.and (decide (Nat.lt i w)) (Nat.testBit n i) := by
  dsimp only [BitVec.getLsbD]
  rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]

def BitVec.signExtend {w : Nat} (v : Nat) (x : BitVec w) : BitVec v :=
  BitVec.ofInt v x.toInt

theorem BitVec.toInt_signExtend_of_le {w v : Nat} {x : BitVec w} (h : Nat.le w v) :
    (BitVec.signExtend v x).toInt = x.toInt := by
  dsimp only [BitVec.signExtend]
  cases w with
  | zero =>
    have hx0 : x.toNat = 0 := by have hlt := x.isLt; omega
    have hxi : x.toInt = 0 := by
      rw [BitVec.toInt_eq_toNat_cond, hx0]
      try rfl
    rw [hxi]
    cases v with
    | zero => rfl
    | succ v' =>
      have hp : Nat.lt 0 (Nat.pow 2 v') := Nat.two_pow_pos v'
      have hlo : Int.le (Int.neg (Int.ofNat (Nat.pow 2 v'))) (Int.ofNat 0) := by omega
      have hhi : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.pow 2 v')) := hp
      exact BitVec.toInt_ofInt_of_bounds hlo hhi
  | succ w' =>
    cases v with
    | zero => exfalso; exact Nat.not_le_of_gt (Nat.succ_le_succ (Nat.zero_le w')) h
    | succ v' =>
      have hwv : Nat.le w' v' := Nat.le_of_succ_le_succ h
      have hpow : Nat.le (Nat.pow 2 w') (Nat.pow 2 v') := @Nat.pow_le_pow_right 2 (Nat.le_refl 1) w' v' hwv
      have hlo0 : Int.le (Int.neg (Int.ofNat (Nat.pow 2 w'))) x.toInt := by
        have h := BitVec.le_toInt x; rw [Int.pow_ofNat_eq] at h; exact h
      have hhi0 : Int.lt x.toInt (Int.ofNat (Nat.pow 2 w')) := by
        have h : Int.lt x.toInt (Int.pow (Int.ofNat 2) (Nat.sub (Nat.succ w') 1)) := BitVec.toInt_lt
        rw [Int.pow_ofNat_eq] at h; exact h
      have hlo : Int.le (Int.neg (Int.ofNat (Nat.pow 2 v'))) x.toInt := by omega
      have hhi : Int.lt x.toInt (Int.ofNat (Nat.pow 2 v')) := by omega
      exact BitVec.toInt_ofInt_of_bounds hlo hhi

theorem BitVec.getElem_and {w : Nat} {x y : BitVec w} {i : Nat} :
    (BitVec.and x y).getLsbD i = Bool.and (x.getLsbD i) (y.getLsbD i) :=
  BitVec.getLsbD_and

theorem BitVec.getElem_or {w : Nat} {x y : BitVec w} {i : Nat} :
    (BitVec.or x y).getLsbD i = Bool.or (x.getLsbD i) (y.getLsbD i) :=
  BitVec.getLsbD_or

theorem BitVec.getElem_xor {w : Nat} {x y : BitVec w} {i : Nat} :
    (BitVec.xor x y).getLsbD i = Bool.xor (x.getLsbD i) (y.getLsbD i) :=
  BitVec.getLsbD_xor

theorem BitVec.getElem_zero {w i : Nat} :
    (BitVec.ofNat w 0).getLsbD i = false :=
  BitVec.getLsbD_zero

theorem BitVec.getElem_ushiftRight {w : Nat} {x : BitVec w} {s i : Nat} :
    (BitVec.ushiftRight x s).getLsbD i = x.getLsbD (Nat.add s i) :=
  BitVec.getLsbD_ushiftRight

theorem BitVec.ofInt_ofNat {w n : Nat} :
    BitVec.ofInt w (Int.ofNat n) = BitVec.ofNat w n := rfl

theorem BitVec.xor_self {w : Nat} {x : BitVec w} :
    BitVec.xor x x = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  have hb : ∀ (b : Bool), Bool.xor b b = false := by intro b; cases b <;> rfl
  exact hb (x.getLsbD i)

theorem BitVec.toInt_eq_toNat_of_lt {n : Nat} {x : BitVec n}
    (h : Nat.lt (Nat.mul 2 x.toNat) (Nat.pow 2 n)) :
    x.toInt = Int.ofNat x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos h]

theorem BitVec.getLsbD_truncate {w v : Nat} {x : BitVec w} {i : Nat} :
    (BitVec.truncate v x).getLsbD i = Bool.and (decide (Nat.lt i v)) (x.getLsbD i) := by
  dsimp only [BitVec.truncate]
  rw [BitVec.getLsbD_ofNat]
  rfl

theorem Nat.testBit_two_pow {n m : Nat} :
    Nat.testBit (Nat.pow 2 n) m = decide (n = m) := by
  by_cases h : n = m
  · subst h
    simp only [eq_self, decide_true]
    dsimp only [Nat.testBit]
    have hp : Nat.lt 0 (Nat.pow 2 n) := Nat.two_pow_pos n
    have h1 : Nat.div (Nat.pow 2 n) (Nat.pow 2 n) = 1 :=
      Eq.trans (Nat.congr (fun t => Nat.div t (Nat.pow 2 n)) (Eq.symm (Nat.one_mul (Nat.pow 2 n)))) (Nat.mul_div_cancel 1 hp)
    rw [h1]; try rfl
  · simp only [h, decide_false]
    by_cases hlt : Nat.lt n m
    · have hle : Nat.le (Nat.succ n) m := hlt
      have hp1 : Nat.lt (Nat.pow 2 n) (Nat.pow 2 (Nat.succ n)) := by
        rw [Nat.pow_succ']; have := Nat.two_pow_pos n; omega
      have hp2 : Nat.le (Nat.pow 2 (Nat.succ n)) (Nat.pow 2 m) := @Nat.pow_le_pow_right 2 (Nat.le_refl 1) _ _ hle
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp1 hp2)
    · have hgt : Nat.lt m n := by omega
      have hpow : Nat.pow 2 n = Nat.mul (Nat.pow 2 m) (Nat.pow 2 (Nat.sub n m)) := by
        rw [← Nat.pow_add, Nat.add_comm m, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
      have h2m : Nat.lt 0 (Nat.pow 2 m) := Nat.two_pow_pos m
      have hdiv : Nat.div (Nat.pow 2 n) (Nat.pow 2 m) = Nat.pow 2 (Nat.sub n m) := by
        rw [hpow, Nat.mul_comm, Nat.mul_div_cancel _ h2m]
      have hnm : Nat.pow 2 (Nat.sub n m) = Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub n m) 1)) := by
        rw [← Nat.pow_succ']; congr 1; omega
      dsimp only [Nat.testBit]
      rw [hdiv, hnm]
      have hmod : Nat.mod (Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub n m) 1))) 2 = 0 := by omega
      rw [hmod]; try rfl

theorem Nat.mod_mod (a n : Nat) : Nat.mod (Nat.mod a n) n = Nat.mod a n := by
  cases n with
  | zero => rw [Nat.mod_zero, Nat.mod_zero]
  | succ k => exact Nat.mod_eq_of_lt (Nat.mod_lt a (Nat.succ_le_succ (Nat.zero_le k)))

theorem BitVec.add_assoc {w : Nat} (a b c : BitVec w) :
    BitVec.add (BitVec.add a b) c = BitVec.add a (BitVec.add b c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod a.toNat (Nat.mod (Nat.add b.toNat c.toNat) (Nat.pow 2 w)), Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

theorem BitVec.add_comm {w : Nat} (a b : BitVec w) :
    BitVec.add a b = BitVec.add b a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, Nat.add_comm]

theorem BitVec.add_zero {w : Nat} (a : BitVec w) :
    BitVec.add a (BitVec.ofNat w 0) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt a.isLt

theorem BitVec.zero_add {w : Nat} (a : BitVec w) :
    BitVec.add (BitVec.ofNat w 0) a = a := by
  rw [BitVec.add_comm]
  exact BitVec.add_zero a

theorem BitVec.shiftLeft_zero {w : Nat} (x : BitVec w) :
    BitVec.shiftLeft x 0 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change Nat.mod (Nat.mul x.toNat 1) (Nat.pow 2 w) = x.toNat
  rw [Nat.mul_one]
  exact Nat.mod_eq_of_lt x.isLt

theorem BitVec.mul_one {w : Nat} (x : BitVec w) :
    BitVec.mul x (BitVec.ofNat w 1) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
  exact Nat.mod_eq_of_lt x.isLt

theorem BitVec.one_mul {w : Nat} (x : BitVec w) :
    BitVec.mul (BitVec.ofNat w 1) x = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
  exact Nat.mod_eq_of_lt x.isLt

theorem Int.mul_tdiv_add_tmod (a b : Int) : Int.add (Int.mul b (Int.tdiv a b)) (Int.tmod a b) = a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [Int.tdiv, Int.tmod]
      rw [← Int.ofNat_mul, ← Int.ofNat_add, Nat.div_add_mod]
    | negSucc n =>
      dsimp only [Int.tdiv, Int.tmod]
      have h1 : Int.mul (Int.negSucc n) (Int.negOfNat (Nat.div m (Nat.succ n))) = Int.ofNat (Nat.mul (Nat.succ n) (Nat.div m (Nat.succ n))) := by
        rw [← Int.neg_ofNat_eq_negOfNat]
        have hs : Int.negSucc n = Int.neg (Int.ofNat (Nat.succ n)) := rfl
        rw [hs, Int.neg_mul_neg, ← Int.ofNat_mul]
      rw [h1, ← Int.ofNat_add, Nat.div_add_mod]
  | negSucc m =>
    cases b with
    | ofNat n =>
      dsimp only [Int.tdiv, Int.tmod]
      rw [← Int.neg_ofNat_eq_negOfNat, ← Int.neg_ofNat_eq_negOfNat, Int.mul_neg, ← Int.ofNat_mul]
      rw [← Int.neg_add, ← Int.ofNat_add, Nat.div_add_mod]; try rfl
    | negSucc n =>
      dsimp only [Int.tdiv, Int.tmod]
      rw [← Int.neg_ofNat_eq_negOfNat]
      have hs : Int.negSucc n = Int.neg (Int.ofNat (Nat.succ n)) := rfl
      rw [hs, Int.neg_mul, ← Int.ofNat_mul, ← Int.neg_add, ← Int.ofNat_add, Nat.div_add_mod]; try rfl

theorem Int.neg_tmod (a b : Int) : Int.tmod (Int.neg a) b = Int.neg (Int.tmod a b) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      cases b with
      | ofNat n => dsimp only [Int.neg, Int.tmod]; rw [Nat.zero_mod]; try rfl
      | negSucc n => dsimp only [Int.neg, Int.tmod]; rw [Nat.zero_mod]; try rfl
    | succ m' =>
      cases b with
      | ofNat n => dsimp only [Int.neg, Int.tmod]; exact Eq.symm (Int.neg_ofNat_eq_negOfNat (Nat.mod (Nat.succ m') n))
      | negSucc n => dsimp only [Int.neg, Int.tmod]; exact Eq.symm (Int.neg_ofNat_eq_negOfNat (Nat.mod (Nat.succ m') (Nat.succ n)))
  | negSucc m =>
    cases b with
    | ofNat n => dsimp only [Int.neg, Int.tmod]; exact Eq.symm (Int.neg_negOfNat (Nat.mod (Nat.succ m) n))
    | negSucc n => dsimp only [Int.neg, Int.tmod]; exact Eq.symm (Int.neg_negOfNat (Nat.mod (Nat.succ m) (Nat.succ n)))

theorem Int.tmod_lt_of_pos (a : Int) {b : Int} (hb : Int.lt (Int.ofNat 0) b) : Int.lt (Int.tmod a b) b := by
  cases b with
  | negSucc k => exfalso; omega
  | ofNat n =>
    cases a with
    | ofNat m =>
      dsimp only [Int.tmod]
      exact Nat.mod_lt m hb
    | negSucc m =>
      dsimp only [Int.tmod]
      rw [← Int.neg_ofNat_eq_negOfNat]
      omega

theorem Int.fdiv_eq_ediv_of_nonneg (a : Int) {b : Int} (hb : Int.le (Int.ofNat 0) b) :
    Int.fdiv a b = Int.div a b := by
  cases b with
  | negSucc k => exfalso; omega
  | ofNat n =>
    cases a with
    | ofNat m =>
      cases m with
      | zero => dsimp only [Int.fdiv, Int.div]; rw [Nat.zero_div]
      | succ m' => rfl
    | negSucc m =>
      cases n with
      | zero => rfl
      | succ n' => rfl

theorem Int.mul_lt_mul_of_pos_left {a b c : Int} (h : Int.lt a b) (hc : Int.lt (Int.ofNat 0) c) :
    Int.lt (Int.mul c a) (Int.mul c b) := by
  cases c with
  | ofNat w => exact Int.mul_lt_mul_ofNat_left hc h
  | negSucc k => exfalso; omega

theorem Int.mul_nonpos_of_nonpos_of_nonneg {a b : Int} (ha : Int.le a (Int.ofNat 0)) (hb : Int.le (Int.ofNat 0) b) :
    Int.le (Int.mul a b) (Int.ofNat 0) := by
  have h := Int.mul_le_mul_of_nonneg_right ha hb
  rw [Int.zero_mul] at h; exact h

theorem Int.mul_nonpos_of_nonneg_of_nonpos {a b : Int} (ha : Int.le (Int.ofNat 0) a) (hb : Int.le b (Int.ofNat 0)) :
    Int.le (Int.mul a b) (Int.ofNat 0) := by
  rw [Int.mul_comm]; exact Int.mul_nonpos_of_nonpos_of_nonneg hb ha

theorem Int.mul_nonneg_of_nonpos_of_nonpos {a b : Int} (ha : Int.le a (Int.ofNat 0)) (hb : Int.le b (Int.ofNat 0)) :
    Int.le (Int.ofNat 0) (Int.mul a b) := by
  have h := Int.mul_nonneg (by omega : Int.le (Int.ofNat 0) (Int.neg a)) (by omega : Int.le (Int.ofNat 0) (Int.neg b))
  rw [Int.neg_mul_neg] at h; exact h

theorem Int.mul_neg_of_neg_of_pos {a b : Int} (ha : Int.lt a (Int.ofNat 0)) (hb : Int.lt (Int.ofNat 0) b) :
    Int.lt (Int.mul a b) (Int.ofNat 0) := by
  have h := Int.mul_lt_mul_of_pos_left ha hb
  rw [Int.mul_zero, Int.mul_comm] at h; exact h

theorem Int.mul_neg_of_pos_of_neg {a b : Int} (ha : Int.lt (Int.ofNat 0) a) (hb : Int.lt b (Int.ofNat 0)) :
    Int.lt (Int.mul a b) (Int.ofNat 0) := by
  rw [Int.mul_comm]; exact Int.mul_neg_of_neg_of_pos hb ha

theorem Int.add_mul_ediv_right (a b : Int) {c : Int} (hc : c ≠ 0) :
    Int.div (Int.add a (Int.mul b c)) c = Int.add (Int.div a c) b := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => exfalso; exact hc rfl
    | succ k =>
      have hk : Nat.lt 0 (Nat.succ k) := Nat.succ_le_succ (Nat.zero_le k)
      have hpos : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.succ k)) := hk
      have hdm := Int.ediv_add_emod a (Int.ofNat (Nat.succ k))
      have hr0 := Int.emod_nonneg_nat a hk
      have hrl := Int.emod_lt a hk
      have h1 : Int.le (Int.add (Int.div a (Int.ofNat (Nat.succ k))) b) (Int.div (Int.add a (Int.mul b (Int.ofNat (Nat.succ k)))) (Int.ofNat (Nat.succ k))) := by
        apply Int.le_ediv_of_mul_le_nat hk
        rw [Int.mul_add, Int.mul_comm (Int.ofNat (Nat.succ k)) b]; omega
      have h2 : Int.lt (Int.div (Int.add a (Int.mul b (Int.ofNat (Nat.succ k)))) (Int.ofNat (Nat.succ k))) (Int.add (Int.add (Int.div a (Int.ofNat (Nat.succ k))) b) (Int.ofNat 1)) := by
        apply Int.ediv_lt_of_lt_mul hpos
        rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_comm (Int.div a (Int.ofNat (Nat.succ k)))]; omega
      omega
  | negSucc k =>
    have hs : Int.negSucc k = Int.neg (Int.ofNat (Nat.succ k)) := rfl
    have hk : Nat.lt 0 (Nat.succ k) := Nat.succ_le_succ (Nat.zero_le k)
    have hpos : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.succ k)) := hk
    rw [hs, Int.ediv_neg, Int.ediv_neg, Int.mul_neg, ← Int.neg_mul]
    have hdm := Int.ediv_add_emod a (Int.ofNat (Nat.succ k))
    have hr0 := Int.emod_nonneg_nat a hk
    have hrl := Int.emod_lt a hk
    have h1 : Int.le (Int.add (Int.div a (Int.ofNat (Nat.succ k))) (Int.neg b)) (Int.div (Int.add a (Int.mul (Int.neg b) (Int.ofNat (Nat.succ k)))) (Int.ofNat (Nat.succ k))) := by
      apply Int.le_ediv_of_mul_le_nat hk
      rw [Int.mul_add, Int.mul_comm (Int.ofNat (Nat.succ k)) (Int.neg b)]; omega
    have h2 : Int.lt (Int.div (Int.add a (Int.mul (Int.neg b) (Int.ofNat (Nat.succ k)))) (Int.ofNat (Nat.succ k))) (Int.add (Int.add (Int.div a (Int.ofNat (Nat.succ k))) (Int.neg b)) (Int.ofNat 1)) := by
      apply Int.ediv_lt_of_lt_mul hpos
      rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_comm (Int.div a (Int.ofNat (Nat.succ k)))]; omega
    omega

theorem Int.dvd_iff_emod_eq_zero (a b : Int) : Int.dvd a b ↔ Int.mod b a = Int.ofNat 0 := by
  constructor
  · intro h
    cases h with
    | intro c hc =>
      rw [hc, Int.mul_comm]
      exact Int.mul_emod_left c a
  · intro h
    refine ⟨Int.div b a, ?_⟩
    have hdm := Int.ediv_add_emod b a
    rw [h, Int.add_zero] at hdm
    exact Eq.symm hdm

instance instDecidableIntDvd (a b : Int) : Decidable (Int.dvd a b) :=
  if h : Int.mod b a = Int.ofNat 0 then
    Decidable.isTrue ((Int.dvd_iff_emod_eq_zero a b).mpr h)
  else
    Decidable.isFalse (fun hd => h ((Int.dvd_iff_emod_eq_zero a b).mp hd))

instance instDecidableDvdInt (a b : Int) : Decidable (a ∣ b) :=
  instDecidableIntDvd a b

private theorem Int.ediv_ediv_pos (x : Int) {y z : Nat} (hy : Nat.lt 0 y) (hz : Nat.lt 0 z) :
    Int.div (Int.div x (Int.ofNat y)) (Int.ofNat z) = Int.div x (Int.ofNat (Nat.mul y z)) := by
  have hyz : Nat.lt 0 (Nat.mul y z) := Nat.mul_pos hy hz
  have h1 := Int.ediv_add_emod x (Int.ofNat y)
  have hr1_lo := Int.emod_nonneg_nat x hy
  have hr1_hi := Int.emod_lt x hy
  have h2 := Int.ediv_add_emod (Int.div x (Int.ofNat y)) (Int.ofNat z)
  have hr2_lo := Int.emod_nonneg_nat (Int.div x (Int.ofNat y)) hz
  have hr2_hi := Int.emod_lt (Int.div x (Int.ofNat y)) hz
  have hx : x = Int.add (Int.mul (Int.ofNat (Nat.mul y z)) (Int.div (Int.div x (Int.ofNat y)) (Int.ofNat z))) (Int.add (Int.mul (Int.ofNat y) (Int.mod (Int.div x (Int.ofNat y)) (Int.ofNat z))) (Int.mod x (Int.ofNat y))) := by
    rw [Int.ofNat_mul, Int.mul_assoc, ← Int.add_assoc, ← Int.mul_add, h2, h1]
  have hrem_lo : Int.le (Int.ofNat 0) (Int.add (Int.mul (Int.ofNat y) (Int.mod (Int.div x (Int.ofNat y)) (Int.ofNat z))) (Int.mod x (Int.ofNat y))) := by
    have hm := Int.mul_nonneg (by omega : Int.le (Int.ofNat 0) (Int.ofNat y)) hr2_lo; omega
  have hrem_hi : Int.lt (Int.add (Int.mul (Int.ofNat y) (Int.mod (Int.div x (Int.ofNat y)) (Int.ofNat z))) (Int.mod x (Int.ofNat y))) (Int.ofNat (Nat.mul y z)) := by
    have hm := Int.mul_le_mul_of_nonneg_left (by omega : Int.le (Int.mod (Int.div x (Int.ofNat y)) (Int.ofNat z)) (Int.sub (Int.ofNat z) (Int.ofNat 1))) (by omega : Int.le (Int.ofNat 0) (Int.ofNat y))
    have hmz : Int.mul (Int.ofNat y) (Int.sub (Int.ofNat z) (Int.ofNat 1)) = Int.sub (Int.ofNat (Nat.mul y z)) (Int.ofNat y) := by
      rw [Int.mul_sub, Int.mul_one, ← Int.ofNat_mul]
    omega
  have hle : Int.le (Int.div (Int.div x (Int.ofNat y)) (Int.ofNat z)) (Int.div x (Int.ofNat (Nat.mul y z))) := by
    apply Int.le_ediv_of_mul_le_nat hyz; omega
  have hlt : Int.lt (Int.div x (Int.ofNat (Nat.mul y z))) (Int.add (Int.div (Int.div x (Int.ofNat y)) (Int.ofNat z)) (Int.ofNat 1)) := by
    have hpos : Int.lt (Int.ofNat 0) (Int.ofNat (Nat.mul y z)) := hyz
    apply Int.ediv_lt_of_lt_mul hpos
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (Int.div (Int.div x (Int.ofNat y)) (Int.ofNat z))]; omega
  omega

private theorem Int.neg_ediv_pos (a : Int) {d : Nat} (hd : Nat.lt 0 d) :
    Int.div (Int.neg a) (Int.ofNat d) = Int.sub (Int.neg (Int.div a (Int.ofNat d))) (if Int.dvd (Int.ofNat d) a then Int.ofNat 0 else Int.ofNat 1) := by
  have hdm := Int.ediv_add_emod a (Int.ofNat d)
  have hr0 := Int.emod_nonneg_nat a hd
  have hrl := Int.emod_lt a hd
  have hpos : Int.lt (Int.ofNat 0) (Int.ofNat d) := hd
  split
  · rename_i hdvd
    cases hdvd with
    | intro c hc =>
      rw [hc, Int.mul_comm (Int.ofNat d) c]
      have h1 : Int.div (Int.mul c (Int.ofNat d)) (Int.ofNat d) = c := by
        have := Int.add_mul_ediv_right (Int.ofNat 0) c (by omega : Int.ofNat d ≠ 0)
        rw [Int.zero_add] at this
        have hz : Int.div (Int.ofNat 0) (Int.ofNat d) = Int.ofNat 0 := by dsimp only [Int.div]; rw [Nat.zero_div]
        rw [hz, Int.zero_add] at this; exact this
      have h2 : Int.div (Int.neg (Int.mul c (Int.ofNat d))) (Int.ofNat d) = Int.neg c := by
        rw [← Int.neg_mul]
        have := Int.add_mul_ediv_right (Int.ofNat 0) (Int.neg c) (by omega : Int.ofNat d ≠ 0)
        rw [Int.zero_add] at this
        have hz : Int.div (Int.ofNat 0) (Int.ofNat d) = Int.ofNat 0 := by dsimp only [Int.div]; rw [Nat.zero_div]
        rw [hz, Int.zero_add] at this; exact this
      rw [h1, h2]; omega
  · rename_i hndvd
    have hr_pos : Int.lt (Int.ofNat 0) (Int.mod a (Int.ofNat d)) := by
      by_cases hz : Int.mod a (Int.ofNat d) = Int.ofNat 0
      · exfalso
        apply hndvd
        refine ⟨Int.div a (Int.ofNat d), ?_⟩
        omega
      · omega
    have hle : Int.le (Int.sub (Int.neg (Int.div a (Int.ofNat d))) (Int.ofNat 1)) (Int.div (Int.neg a) (Int.ofNat d)) := by
      apply Int.le_ediv_of_mul_le_nat hd
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega
    have hlt : Int.lt (Int.div (Int.neg a) (Int.ofNat d)) (Int.add (Int.sub (Int.neg (Int.div a (Int.ofNat d))) (Int.ofNat 1)) (Int.ofNat 1)) := by
      apply Int.ediv_lt_of_lt_mul hpos
      rw [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_comm (Int.div a (Int.ofNat d))]; omega
    omega

theorem Int.ediv_zero (a : Int) : Int.div a (Int.ofNat 0) = Int.ofNat 0 := by
  cases a with
  | ofNat m => dsimp only [Int.div]; rw [Nat.div_zero]
  | negSucc m => rfl

theorem Int.zero_ediv (b : Int) : Int.div (Int.ofNat 0) b = Int.ofNat 0 := by
  cases b with
  | ofNat n => dsimp only [Int.div]; rw [Nat.zero_div]
  | negSucc n => dsimp only [Int.div]; rw [Nat.zero_div]; try rfl

theorem Int.ediv_ediv {x y z : Int} :
    Int.div (Int.div x y) z = Int.sub (Int.div x (Int.mul y z)) (if Int.lt y (Int.ofNat 0) ∧ ¬ (z ∣ Int.div x y) then Int.sign z else Int.ofNat 0) := by
  cases y with
  | ofNat yn =>
    have hnlt : ¬ (Int.lt (Int.ofNat yn) (Int.ofNat 0) ∧ ¬ (z ∣ Int.div x (Int.ofNat yn))) := fun h => by have := h.1; omega
    rw [if_neg hnlt, Int.sub_zero]
    cases yn with
    | zero => rw [Int.zero_mul, Int.ediv_zero, Int.zero_ediv, Int.ediv_zero]
    | succ y' =>
      have hy : Nat.lt 0 (Nat.succ y') := Nat.succ_le_succ (Nat.zero_le y')
      cases z with
      | ofNat zn =>
        cases zn with
        | zero => rw [Int.mul_zero, Int.ediv_zero, Int.ediv_zero]
        | succ z' =>
          have hz : Nat.lt 0 (Nat.succ z') := Nat.succ_le_succ (Nat.zero_le z')
          rw [← Int.ofNat_mul]
          exact Int.ediv_ediv_pos x hy hz
      | negSucc z' =>
        have hz : Nat.lt 0 (Nat.succ z') := Nat.succ_le_succ (Nat.zero_le z')
        have hsz : Int.negSucc z' = Int.neg (Int.ofNat (Nat.succ z')) := rfl
        rw [hsz, Int.ediv_neg, Int.mul_neg, Int.ediv_neg, ← Int.ofNat_mul, Int.ediv_ediv_pos x hy hz]
  | negSucc y' =>
    have hy : Nat.lt 0 (Nat.succ y') := Nat.succ_le_succ (Nat.zero_le y')
    have hsy : Int.negSucc y' = Int.neg (Int.ofNat (Nat.succ y')) := rfl
    cases z with
    | ofNat zn =>
      cases zn with
      | zero =>
        have hs0 : Int.sign (Int.ofNat 0) = Int.ofNat 0 := rfl
        rw [Int.mul_zero, Int.ediv_zero, Int.ediv_zero, hs0]; split <;> omega
      | succ z' =>
        have hz : Nat.lt 0 (Nat.succ z') := Nat.succ_le_succ (Nat.zero_le z')
        rw [hsy, Int.ediv_neg, Int.neg_mul, Int.ediv_neg, ← Int.ofNat_mul, ← Int.ediv_ediv_pos x hy hz]
        rw [Int.neg_ediv_pos (Int.div x (Int.ofNat (Nat.succ y'))) hz]
        have hs1 : Int.sign (Int.ofNat (Nat.succ z')) = Int.ofNat 1 := rfl
        rw [hs1]
        have hdvd_iff : (Int.ofNat (Nat.succ z') ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y')))) ↔ Int.dvd (Int.ofNat (Nat.succ z')) (Int.div x (Int.ofNat (Nat.succ y'))) := by
          constructor
          · intro h; rcases h with ⟨c, hc⟩; refine ⟨Int.neg c, ?_⟩; rw [Int.mul_neg, ← hc, Int.neg_neg]
          · intro h; rcases h with ⟨c, hc⟩; refine ⟨Int.neg c, ?_⟩; rw [Int.mul_neg, ← hc]
        by_cases hd : Int.dvd (Int.ofNat (Nat.succ z')) (Int.div x (Int.ofNat (Nat.succ y')))
        · have hd' : Int.ofNat (Nat.succ z') ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y'))) := hdvd_iff.mpr hd
          have hcond : ¬ (Int.lt (Int.neg (Int.ofNat (Nat.succ y'))) (Int.ofNat 0) ∧ ¬ (Int.ofNat (Nat.succ z') ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y'))))) := fun h => h.2 hd'
          rw [if_pos hd, if_neg hcond]
        · have hnd' : ¬ (Int.ofNat (Nat.succ z') ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y')))) := fun h => hd (hdvd_iff.mp h)
          have hcond : Int.lt (Int.neg (Int.ofNat (Nat.succ y'))) (Int.ofNat 0) ∧ ¬ (Int.ofNat (Nat.succ z') ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y')))) := ⟨by omega, hnd'⟩
          rw [if_neg hd, if_pos hcond]
    | negSucc z' =>
      have hz : Nat.lt 0 (Nat.succ z') := Nat.succ_le_succ (Nat.zero_le z')
      have hsz : Int.negSucc z' = Int.neg (Int.ofNat (Nat.succ z')) := rfl
      have hsm1 : Int.sign (Int.negSucc z') = Int.negSucc 0 := rfl
      rw [hsm1, hsy, hsz, Int.ediv_neg, Int.ediv_neg, Int.neg_mul_neg, ← Int.ofNat_mul, ← Int.ediv_ediv_pos x hy hz]
      rw [Int.neg_ediv_pos (Int.div x (Int.ofNat (Nat.succ y'))) hz]
      have hdvd_iff : (Int.neg (Int.ofNat (Nat.succ z')) ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y')))) ↔ Int.dvd (Int.ofNat (Nat.succ z')) (Int.div x (Int.ofNat (Nat.succ y'))) := by
        constructor
        · intro h; rcases h with ⟨c, hc⟩; refine ⟨c, ?_⟩; rw [Int.neg_mul] at hc; omega
        · intro h; rcases h with ⟨c, hc⟩; refine ⟨c, ?_⟩; rw [Int.neg_mul, ← hc]
      by_cases hd : Int.dvd (Int.ofNat (Nat.succ z')) (Int.div x (Int.ofNat (Nat.succ y')))
      · have hd' : Int.neg (Int.ofNat (Nat.succ z')) ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y'))) := hdvd_iff.mpr hd
        have hcond : ¬ (Int.lt (Int.neg (Int.ofNat (Nat.succ y'))) (Int.ofNat 0) ∧ ¬ (Int.neg (Int.ofNat (Nat.succ z')) ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y'))))) := fun h => h.2 hd'
        rw [if_pos hd, if_neg hcond]; omega
      · have hnd' : ¬ (Int.neg (Int.ofNat (Nat.succ z')) ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y')))) := fun h => hd (hdvd_iff.mp h)
        have hcond : Int.lt (Int.neg (Int.ofNat (Nat.succ y'))) (Int.ofNat 0) ∧ ¬ (Int.neg (Int.ofNat (Nat.succ z')) ∣ Int.neg (Int.div x (Int.ofNat (Nat.succ y')))) := ⟨by omega, hnd'⟩
        rw [if_neg hd, if_pos hcond]; omega

def Int.bmod (x : Int) (m : Nat) : Int :=
  if Int.lt (Int.mod x (Int.ofNat m)) (Int.div (Int.add (Int.ofNat m) (Int.ofNat 1)) (Int.ofNat 2)) then
    Int.mod x (Int.ofNat m)
  else
    Int.sub (Int.mod x (Int.ofNat m)) (Int.ofNat m)

theorem Int.bmod_def (x : Int) (m : Nat) :
    Int.bmod x m =
      if Int.lt (Int.mod x (Int.ofNat m)) (Int.div (Int.add (Int.ofNat m) (Int.ofNat 1)) (Int.ofNat 2)) then
        Int.mod x (Int.ofNat m)
      else
        Int.sub (Int.mod x (Int.ofNat m)) (Int.ofNat m) := rfl

theorem BitVec.toInt_ofInt {n : Nat} (i : Int) : (BitVec.ofInt n i).toInt = Int.bmod i (Nat.pow 2 n) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt, Int.bmod_def]
  have hp : Nat.lt 0 (Nat.pow 2 n) := Nat.two_pow_pos n
  have hr0 := Int.emod_nonneg_nat i hp
  have hrl := Int.emod_lt i hp
  cases n with
  | zero =>
    have h20 : Nat.pow 2 0 = 1 := rfl
    rw [h20] at hr0 hrl ⊢
    have h11 : Int.div (Int.add (Int.ofNat 1) (Int.ofNat 1)) (Int.ofNat 2) = Int.ofNat 1 := rfl
    rw [h11]
    split <;> split <;> omega
  | succ k =>
    have h2k : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
    rw [h2k] at hr0 hrl ⊢
    have hhalf : Int.div (Int.add (Int.ofNat (Nat.mul 2 (Nat.pow 2 k))) (Int.ofNat 1)) (Int.ofNat 2) = Int.ofNat (Nat.pow 2 k) := by
      have h1 := Int.add_mul_ediv_right (Int.ofNat 1) (Int.ofNat (Nat.pow 2 k)) (by omega : Int.ofNat 2 ≠ Int.ofNat 0)
      rw [Int.mul_comm (Int.ofNat (Nat.pow 2 k)), Int.add_comm (Int.ofNat 1), ← Int.ofNat_mul] at h1
      have h12 : Int.div (Int.ofNat 1) (Int.ofNat 2) = Int.ofNat 0 := rfl
      rw [h12, Int.zero_add] at h1
      exact h1
    rw [hhalf]
    split <;> split <;> omega

theorem BitVec.eq_of_toInt_eq {n : Nat} {x y : BitVec n} (h : x.toInt = y.toInt) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
  apply BitVec.eq_of_toNat_eq
  split at h <;> split at h <;> omega

theorem BitVec.getLsbD_ofInt_one (w i : Nat) :
    (BitVec.ofInt w (Int.ofNat 1)).getLsbD i = Bool.and (decide (Nat.lt i w)) (decide (i = 0)) := by
  change (BitVec.ofNat w 1).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, Nat.testBit_one]

theorem Int.bmod_eq_of_le {a : Int} {n : Nat}
    (hlo : Int.le (Int.neg (Int.ofNat (Nat.div n 2))) a)
    (hhi : Int.lt a (Int.ofNat (Nat.div (Nat.add n 1) 2))) : Int.bmod a n = a := by
  rw [Int.bmod_def]
  have hdn : Int.div (Int.add (Int.ofNat n) (Int.ofNat 1)) (Int.ofNat 2) = Int.ofNat (Nat.div (Nat.add n 1) 2) := by
    rfl
  rw [hdn]
  by_cases ha : Int.le (Int.ofNat 0) a
  · have hmod : Int.mod a (Int.ofNat n) = a := Int.emod_eq_of_lt ha (by omega)
    rw [hmod]
    split <;> omega
  · have hmod : Int.mod a (Int.ofNat n) = Int.add a (Int.ofNat n) := by
      have h1 := Int.add_emod_right a (Int.ofNat n)
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split <;> omega

theorem Int.pow_succ (a : Int) (n : Nat) : Int.pow a (Nat.succ n) = Int.mul (Int.pow a n) a := rfl

theorem Int.pow_add (a : Int) (m n : Nat) : Int.pow a (Nat.add m n) = Int.mul (Int.pow a m) (Int.pow a n) := by
  induction n with
  | zero => rw [Nat.add_zero]; change Int.pow a m = Int.mul (Int.pow a m) (Int.ofNat 1); rw [Int.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem Int.emod_emod (a n : Int) : Int.mod (Int.mod a n) n = Int.mod a n := by
  by_cases hn : n = Int.ofNat 0
  · rw [hn]
    have h0 := Int.mul_ediv_add_emod a (Int.ofNat 0)
    have h00 := Int.mul_ediv_add_emod (Int.mod a (Int.ofNat 0)) (Int.ofNat 0)
    rw [Int.zero_mul] at h0 h00
    omega
  · by_cases hpos : Int.lt (Int.ofNat 0) n
    · exact Int.emod_eq_of_lt (Int.emod_nonneg a hn) (Int.emod_lt_of_pos a hpos)
    · have hnp : Int.lt (Int.ofNat 0) (Int.neg n) := by omega
      have h1 : Int.mod a n = Int.mod a (Int.neg n) := by
        have hq := Int.mul_ediv_add_emod a n
        have hqn := Int.mul_ediv_add_emod a (Int.neg n)
        have hd := Int.ediv_neg a n
        rw [hd, Int.neg_mul_neg] at hqn
        omega
      rw [h1]
      have h2 : Int.mod (Int.mod a (Int.neg n)) n = Int.mod (Int.mod a (Int.neg n)) (Int.neg n) := by
        have hq := Int.mul_ediv_add_emod (Int.mod a (Int.neg n)) n
        have hqn := Int.mul_ediv_add_emod (Int.mod a (Int.neg n)) (Int.neg n)
        have hd := Int.ediv_neg (Int.mod a (Int.neg n)) n
        rw [hd, Int.neg_mul_neg] at hqn
        omega
      rw [h2]
      exact Int.emod_eq_of_lt (Int.emod_nonneg a (by omega)) (Int.emod_lt_of_pos a hnp)

theorem Int.add_mul_emod_self (a b c : Int) :
    Int.mod (Int.add a (Int.mul b c)) c = Int.mod a c := by
  by_cases hc : c = Int.ofNat 0
  · rw [hc, Int.mul_zero, Int.add_zero]
  · have hd := Int.add_mul_ediv_right a b hc
    have h1 := Int.mul_ediv_add_emod (Int.add a (Int.mul b c)) c
    have h2 := Int.mul_ediv_add_emod a c
    rw [hd, Int.mul_add, Int.mul_comm c b] at h1
    omega

theorem Int.mul_emod (a b n : Int) :
    Int.mod (Int.mul a b) n = Int.mod (Int.mul (Int.mod a n) (Int.mod b n)) n := by
  have ha := Int.mul_ediv_add_emod a n
  have hb := Int.mul_ediv_add_emod b n
  have h1 : Int.mul a b = Int.add (Int.mul (Int.mod a n) (Int.mod b n))
      (Int.mul (Int.add (Int.mul (Int.div a n) b) (Int.mul (Int.mod a n) (Int.div b n))) n) := by
    have he1 : Int.mul a b = Int.mul (Int.add (Int.mul n (Int.div a n)) (Int.mod a n)) b := by rw [ha]
    have he2 : Int.mul (Int.mod a n) b = Int.mul (Int.mod a n) (Int.add (Int.mul n (Int.div b n)) (Int.mod b n)) := by rw [hb]
    rw [he1, Int.add_mul, he2, Int.mul_add]
    have hmul1 : Int.mul (Int.mul n (Int.div a n)) b = Int.mul (Int.mul (Int.div a n) b) n := by
      rw [Int.mul_comm n (Int.div a n), Int.mul_assoc, Int.mul_comm n b, ← Int.mul_assoc]
    have hmul2 : Int.mul (Int.mod a n) (Int.mul n (Int.div b n)) = Int.mul (Int.mul (Int.mod a n) (Int.div b n)) n := by
      rw [Int.mul_comm n (Int.div b n), ← Int.mul_assoc]
    rw [hmul1, hmul2, Int.add_mul (Int.mul (Int.div a n) b) (Int.mul (Int.mod a n) (Int.div b n)) n]
    omega
  rw [h1, Int.add_mul_emod_self]

theorem Int.natAbs_of_nonneg {a : Int} (h : Int.le (Int.ofNat 0) a) : Int.ofNat (Int.natAbs a) = a := by
  cases a with
  | ofNat n => rfl
  | negSucc n => exfalso; omega

theorem Int.natAbs_neg (a : Int) : Int.natAbs (Int.neg a) = Int.natAbs a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

theorem Int.mul_pos {a b : Int} (ha : Int.lt (Int.ofNat 0) a) (hb : Int.lt (Int.ofNat 0) b) :
    Int.lt (Int.ofNat 0) (Int.mul a b) := by
  have h1 := Int.mul_lt_mul_of_pos_left hb ha
  rw [Int.mul_zero] at h1
  exact h1

theorem BitVec.sub_add_cancel {w : Nat} (x y : BitVec w) : BitVec.add (BitVec.sub x y) y = x := by
  have hx : x = BitVec.ofInt w x.toInt := Eq.symm BitVec.ofInt_toInt
  have hy : y = BitVec.ofInt w y.toInt := Eq.symm BitVec.ofInt_toInt
  rw [hx, hy, ← BitVec.ofInt_sub, ← BitVec.ofInt_add]
  congr 1; omega

def BitVec.allOnes (w : Nat) : BitVec w := BitVec.ofNat w (Nat.sub (Nat.pow 2 w) 1)

theorem BitVec.getLsbD_allOnes {w i : Nat} : (BitVec.allOnes w).getLsbD i = decide (Nat.lt i w) := by
  dsimp only [BitVec.allOnes]
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  cases decide (Nat.lt i w) <;> rfl

def BitVec.zeroExtend {w : Nat} (v : Nat) (x : BitVec w) : BitVec v := BitVec.truncate v x

theorem BitVec.getLsbD_zeroExtend {w v i : Nat} {x : BitVec w} :
    (BitVec.zeroExtend v x).getLsbD i = Bool.and (decide (Nat.lt i v)) (x.getLsbD i) :=
  BitVec.getLsbD_truncate

theorem BitVec.zeroExtend_eq_setWidth {w : Nat} (v : Nat) (x : BitVec w) :
    BitVec.zeroExtend v x = BitVec.truncate v x := rfl

theorem BitVec.ofNat_toNat {n : Nat} (m : Nat) (x : BitVec n) :
    BitVec.ofNat m x.toNat = BitVec.truncate m x := rfl

theorem BitVec.truncate_self {n : Nat} (x : BitVec n) : BitVec.truncate n x = x := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

theorem Int.add_emod (a b n : Int) :
    Int.mod (Int.add a b) n = Int.mod (Int.add (Int.mod a n) (Int.mod b n)) n := by
  have ha := Int.mul_ediv_add_emod a n
  have hb := Int.mul_ediv_add_emod b n
  have h1 : Int.add a b = Int.add (Int.add (Int.mod a n) (Int.mod b n))
      (Int.mul (Int.add (Int.div a n) (Int.div b n)) n) := by
    rw [Int.add_mul, Int.mul_comm (Int.div a n) n, Int.mul_comm (Int.div b n) n]
    omega
  rw [h1, Int.add_mul_emod_self]

theorem Nat.testBit_and (a b i : Nat) :
    Nat.testBit (Nat.land a b) i = Bool.and (Nat.testBit a i) (Nat.testBit b i) :=
  Nat.testBit_land a b i

theorem Nat.testBit_shiftRight (x n i : Nat) :
    Nat.testBit (Nat.shr x n) i = Nat.testBit x (Nat.add n i) := by
  dsimp only [Nat.testBit]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem Nat.and_one_is_mod (x : Nat) : Nat.land x 1 = Nat.mod x 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land]
  cases i with
  | zero =>
    have h1 : Nat.testBit 1 0 = Bool.true := rfl
    rw [h1, Bool.and_true, Nat.testBit_zero_eq_beq, Nat.testBit_zero_eq_beq, Nat.mod_mod]
  | succ k =>
    have h1 : Nat.testBit 1 (Nat.succ k) = Bool.false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : Nat.lt 1 (Nat.pow 2 (Nat.succ k)) := by
        have h2 := Nat.two_pow_pos k
        have hs : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
        omega
      rw [Nat.div_eq_of_lt hp]; rfl
    have h2 : Nat.testBit (Nat.mod x 2) (Nat.succ k) = Bool.false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : Nat.lt (Nat.mod x 2) (Nat.pow 2 (Nat.succ k)) := by
        have hlt : Nat.lt (Nat.mod x 2) 2 := Nat.mod_lt x (by omega)
        have hpos := Nat.two_pow_pos k
        have hs : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
        omega
      rw [Nat.div_eq_of_lt hp]; rfl
    rw [h1, Bool.and_false, h2]

theorem Nat.shiftRight_and_distrib {x y n : Nat} :
    Nat.shr (Nat.land x y) n = Nat.land (Nat.shr x n) (Nat.shr y n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_land, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_shiftRight]

theorem Nat.shiftRight_or_distrib {x y n : Nat} :
    Nat.shr (Nat.lor x y) n = Nat.lor (Nat.shr x n) (Nat.shr y n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]

theorem Nat.shiftRight_xor_distrib {x y n : Nat} :
    Nat.shr (Nat.xor x y) n = Nat.xor (Nat.shr x n) (Nat.shr y n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight]

theorem BitVec.toNat_umod {w : Nat} (x y : BitVec w) :
    (BitVec.umod x y).toNat = Nat.mod x.toNat y.toNat := by
  dsimp only [BitVec.umod]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le x.toNat y.toNat) x.isLt)

def BitVec.carry {w : Nat} (i : Nat) (x y : BitVec w) (c : Bool) : Bool :=
  decide (Nat.le (Nat.pow 2 i) (Nat.add (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) (if c = Bool.true then 1 else 0)))

theorem Nat.mod_one (n : Nat) : Nat.mod n 1 = 0 := by
  have h := Nat.mod_lt n (by decide : 0 < 1)
  omega

theorem Nat.shiftRight_succ (a n : Nat) : Nat.shr a (Nat.succ n) = Nat.div (Nat.shr a n) 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, ← Nat.div_div_eq_div_mul]

theorem BitVec.carry_zero {w : Nat} {x y : BitVec w} {c : Bool} :
    BitVec.carry 0 x y c = c := by
  dsimp only [BitVec.carry]
  have hp : Nat.pow 2 0 = 1 := rfl
  rw [hp, Nat.mod_one, Nat.mod_one]
  cases c <;> decide

private theorem nat_mod_two_mul_pow (n i : Nat) :
    Nat.mod n (Nat.pow 2 (Nat.succ i)) = Nat.add (Nat.mul (Nat.mod (Nat.div n (Nat.pow 2 i)) 2) (Nat.pow 2 i)) (Nat.mod n (Nat.pow 2 i)) := by
  have hp : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
  have hs : Nat.pow 2 (Nat.succ i) = Nat.mul 2 (Nat.pow 2 i) := Nat.pow_succ' 2 i
  rw [hs]
  have h1 : n = Nat.add (Nat.mul (Nat.div n (Nat.pow 2 i)) (Nat.pow 2 i)) (Nat.mod n (Nat.pow 2 i)) := by
    rw [Nat.mul_comm]; exact Eq.symm (Nat.div_add_mod n (Nat.pow 2 i))
  have h2 : Nat.div n (Nat.pow 2 i) = Nat.add (Nat.mul 2 (Nat.div (Nat.div n (Nat.pow 2 i)) 2)) (Nat.mod (Nat.div n (Nat.pow 2 i)) 2) :=
    Eq.symm (Nat.div_add_mod (Nat.div n (Nat.pow 2 i)) 2)
  have hlt_r : Nat.lt (Nat.mod n (Nat.pow 2 i)) (Nat.pow 2 i) := Nat.mod_lt n hp
  have hlt_b : Nat.lt (Nat.mod (Nat.div n (Nat.pow 2 i)) 2) 2 := Nat.mod_lt _ (by omega)
  have hrem_lt : Nat.lt (Nat.add (Nat.mul (Nat.mod (Nat.div n (Nat.pow 2 i)) 2) (Nat.pow 2 i)) (Nat.mod n (Nat.pow 2 i))) (Nat.mul 2 (Nat.pow 2 i)) := by
    have hb : Nat.mod (Nat.div n (Nat.pow 2 i)) 2 = 0 ∨ Nat.mod (Nat.div n (Nat.pow 2 i)) 2 = 1 := by omega
    rcases hb with h0 | h1b
    · rw [h0, Nat.zero_mul, Nat.zero_add]; omega
    · rw [h1b, Nat.one_mul]; omega
  have hmul : Nat.mul (Nat.div n (Nat.pow 2 i)) (Nat.pow 2 i) =
      Nat.add (Nat.mul (Nat.mul 2 (Nat.pow 2 i)) (Nat.div (Nat.div n (Nat.pow 2 i)) 2))
        (Nat.mul (Nat.mod (Nat.div n (Nat.pow 2 i)) 2) (Nat.pow 2 i)) := by
    have htmp := congrArg (fun k => Nat.mul k (Nat.pow 2 i)) h2
    rw [Nat.add_mul] at htmp
    have ha : Nat.mul (Nat.mul 2 (Nat.div (Nat.div n (Nat.pow 2 i)) 2)) (Nat.pow 2 i) =
        Nat.mul (Nat.mul 2 (Nat.pow 2 i)) (Nat.div (Nat.div n (Nat.pow 2 i)) 2) := by
      rw [Nat.mul_assoc, Nat.mul_comm (Nat.div (Nat.div n (Nat.pow 2 i)) 2) (Nat.pow 2 i), ← Nat.mul_assoc]
    rw [ha] at htmp
    exact htmp
  have hdecomp : n = Nat.add (Nat.mul (Nat.mul 2 (Nat.pow 2 i)) (Nat.div (Nat.div n (Nat.pow 2 i)) 2))
      (Nat.add (Nat.mul (Nat.mod (Nat.div n (Nat.pow 2 i)) 2) (Nat.pow 2 i)) (Nat.mod n (Nat.pow 2 i))) := by
    omega
  exact Eq.trans (congrArg (fun k => Nat.mod k (Nat.mul 2 (Nat.pow 2 i))) hdecomp)
    (Eq.trans (Nat.mul_add_mod (Nat.mul 2 (Nat.pow 2 i)) (Nat.div (Nat.div n (Nat.pow 2 i)) 2) _) (Nat.mod_eq_of_lt hrem_lt))

private theorem nat_testBit_eq_div_mod (n i : Nat) :
    Nat.testBit n i = decide (Nat.mod (Nat.div n (Nat.pow 2 i)) 2 = 1) := by
  dsimp only [Nat.testBit]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : Nat.lt (Nat.mod (Nat.div n (Nat.pow 2 i)) 2) 2 := Nat.mod_lt _ (by omega)
  have hcases : Nat.mod (Nat.div n (Nat.pow 2 i)) 2 = 0 ∨ Nat.mod (Nat.div n (Nat.pow 2 i)) 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

theorem BitVec.carry_succ {w : Nat} {i : Nat} {x y : BitVec w} {c : Bool} :
    BitVec.carry (Nat.succ i) x y c = Bool.atLeastTwo (x.getLsbD i) (y.getLsbD i) (BitVec.carry i x y c) := by
  dsimp only [BitVec.carry, BitVec.getLsbD, Bool.atLeastTwo]
  rw [nat_mod_two_mul_pow x.toNat i, nat_mod_two_mul_pow y.toNat i]
  rw [nat_testBit_eq_div_mod x.toNat i, nat_testBit_eq_div_mod y.toNat i]
  have hp : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
  have hs : Nat.pow 2 (Nat.succ i) = Nat.mul 2 (Nat.pow 2 i) := Nat.pow_succ' 2 i
  rw [hs]
  have hrx : Nat.lt (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.pow 2 i) := Nat.mod_lt x.toNat hp
  have hry : Nat.lt (Nat.mod y.toNat (Nat.pow 2 i)) (Nat.pow 2 i) := Nat.mod_lt y.toNat hp
  have hbx : Nat.mod (Nat.div x.toNat (Nat.pow 2 i)) 2 = 0 ∨ Nat.mod (Nat.div x.toNat (Nat.pow 2 i)) 2 = 1 := by
    have := Nat.mod_lt (Nat.div x.toNat (Nat.pow 2 i)) (by omega : Nat.lt 0 2); omega
  have hby : Nat.mod (Nat.div y.toNat (Nat.pow 2 i)) 2 = 0 ∨ Nat.mod (Nat.div y.toNat (Nat.pow 2 i)) 2 = 1 := by
    have := Nat.mod_lt (Nat.div y.toNat (Nat.pow 2 i)) (by omega : Nat.lt 0 2); omega
  rcases hbx with hx | hx <;> rcases hby with hy | hy <;>
  · rw [hx, hy]
    try rw [Nat.zero_mul]
    try rw [Nat.one_mul]
    cases c
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      by_cases hc_i : Nat.le (Nat.pow 2 i) (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i)))
      · rw [decide_eq_true hc_i]; simp; try omega
      · rw [decide_eq_false hc_i]; simp; try omega
    · simp only [ite_true]
      by_cases hc_i : Nat.le (Nat.pow 2 i) (Nat.add (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) 1)
      · rw [decide_eq_true hc_i]; simp; try omega
      · rw [decide_eq_false hc_i]; simp; try omega

theorem BitVec.getLsbD_add {w : Nat} {i : Nat} {x y : BitVec w} (i_lt : Nat.lt i w) :
    (BitVec.add x y).getLsbD i = Bool.xor (Bool.xor (x.getLsbD i) (y.getLsbD i)) (BitVec.carry i x y Bool.false) := by
  dsimp only [BitVec.getLsbD, BitVec.carry]
  rw [BitVec.toNat_add, Nat.testBit_mod_two_pow, decide_eq_true i_lt, Bool.true_and]
  rw [nat_testBit_eq_div_mod (Nat.add x.toNat y.toNat) i, nat_testBit_eq_div_mod x.toNat i, nat_testBit_eq_div_mod y.toNat i]
  have hp : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
  have hrx : Nat.lt (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.pow 2 i) := Nat.mod_lt x.toNat hp
  have hry : Nat.lt (Nat.mod y.toNat (Nat.pow 2 i)) (Nat.pow 2 i) := Nat.mod_lt y.toNat hp
  have hx_eq : x.toNat = Nat.add (Nat.mul (Nat.pow 2 i) (Nat.div x.toNat (Nat.pow 2 i))) (Nat.mod x.toNat (Nat.pow 2 i)) :=
    Eq.symm (Nat.div_add_mod x.toNat (Nat.pow 2 i))
  have hy_eq : y.toNat = Nat.add (Nat.mul (Nat.pow 2 i) (Nat.div y.toNat (Nat.pow 2 i))) (Nat.mod y.toNat (Nat.pow 2 i)) :=
    Eq.symm (Nat.div_add_mod y.toNat (Nat.pow 2 i))
  have hma := Nat.mul_add (Nat.pow 2 i) (Nat.div x.toNat (Nat.pow 2 i)) (Nat.div y.toNat (Nat.pow 2 i))
  have hsum : Nat.add x.toNat y.toNat =
      Nat.add (Nat.mul (Nat.pow 2 i) (Nat.add (Nat.div x.toNat (Nat.pow 2 i)) (Nat.div y.toNat (Nat.pow 2 i))))
        (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) := by omega
  have hdiv : Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 i) =
      Nat.add (Nat.add (Nat.div x.toNat (Nat.pow 2 i)) (Nat.div y.toNat (Nat.pow 2 i)))
        (Nat.div (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) (Nat.pow 2 i)) := by
    rw [hsum, Nat.mul_add_div hp]
  rw [hdiv]
  have hmod_add : Nat.mod (Nat.add (Nat.add (Nat.div x.toNat (Nat.pow 2 i)) (Nat.div y.toNat (Nat.pow 2 i)))
      (Nat.div (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) (Nat.pow 2 i))) 2 =
      Nat.mod (Nat.add (Nat.add (Nat.mod (Nat.div x.toNat (Nat.pow 2 i)) 2) (Nat.mod (Nat.div y.toNat (Nat.pow 2 i)) 2))
      (Nat.div (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) (Nat.pow 2 i))) 2 := by
    omega
  rw [hmod_add]
  have hbx : Nat.mod (Nat.div x.toNat (Nat.pow 2 i)) 2 = 0 ∨ Nat.mod (Nat.div x.toNat (Nat.pow 2 i)) 2 = 1 := by
    have := Nat.mod_lt (Nat.div x.toNat (Nat.pow 2 i)) (by omega : Nat.lt 0 2); omega
  have hby : Nat.mod (Nat.div y.toNat (Nat.pow 2 i)) 2 = 0 ∨ Nat.mod (Nat.div y.toNat (Nat.pow 2 i)) 2 = 1 := by
    have := Nat.mod_lt (Nat.div y.toNat (Nat.pow 2 i)) (by omega : Nat.lt 0 2); omega
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  by_cases hcy : Nat.le (Nat.pow 2 i) (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i)))
  · have hd1 : Nat.div (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) (Nat.pow 2 i) = 1 := by
      have heq : Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i)) =
          Nat.add (Nat.mul (Nat.pow 2 i) 1) (Nat.sub (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) (Nat.pow 2 i)) := by
        rw [Nat.mul_one]; omega
      rw [heq, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega)]; rfl
    rw [hd1, decide_eq_true hcy]
    rcases hbx with hx | hx <;> rcases hby with hy | hy <;> (rw [hx, hy]; rfl)
  · have hd0 : Nat.div (Nat.add (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))) (Nat.pow 2 i) = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hd0, decide_eq_false hcy]
    rcases hbx with hx | hx <;> rcases hby with hy | hy <;> (rw [hx, hy]; rfl)

theorem Bool.atLeastTwo_false_left (a b : Bool) : Bool.atLeastTwo Bool.false a b = Bool.and a b := by
  cases a <;> cases b <;> rfl

theorem Bool.atLeastTwo_true_left (a b : Bool) : Bool.atLeastTwo Bool.true a b = Bool.or a b := by
  cases a <;> cases b <;> rfl

theorem Bool.atLeastTwo_false_mid (a b : Bool) : Bool.atLeastTwo a Bool.false b = Bool.and a b := by
  cases a <;> cases b <;> rfl

theorem Bool.atLeastTwo_true_mid (a b : Bool) : Bool.atLeastTwo a Bool.true b = Bool.or a b := by
  cases a <;> cases b <;> rfl

theorem Bool.atLeastTwo_false_right (a b : Bool) : Bool.atLeastTwo a b Bool.false = Bool.and a b := by
  cases a <;> cases b <;> rfl

theorem Bool.atLeastTwo_true_right (a b : Bool) : Bool.atLeastTwo a b Bool.true = Bool.or a b := by
  cases a <;> cases b <;> rfl

theorem BitVec.sub_self {w : Nat} (x : BitVec w) : BitVec.sub x x = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_comm, Nat.add_sub_cancel]
  have hm : Nat.mod (Nat.add 0 (Nat.mul (Nat.pow 2 w) 1)) (Nat.pow 2 w) = 0 := by
    rw [Nat.add_mul_mod_self_left, Nat.zero_mod]
  rw [Nat.zero_add, Nat.mul_one] at hm
  exact hm

theorem BitVec.toInt_zero {w : Nat} : (BitVec.ofNat w 0).toInt = Int.ofNat 0 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero]
  rw [if_pos (Nat.two_pow_pos w)]

theorem BitVec.and_not_self {w : Nat} (x : BitVec w) : BitVec.and x (BitVec.not x) = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, decide_eq_true hi, Bool.true_and]
  cases x.getLsbD i <;> rfl

theorem BitVec.not_and_self {w : Nat} (x : BitVec w) : BitVec.and (BitVec.not x) x = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, decide_eq_true hi, Bool.true_and]
  cases x.getLsbD i <;> rfl

theorem BitVec.add_sub_cancel {w : Nat} (x y : BitVec w) : BitVec.sub (BitVec.add x y) y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have hx := x.isLt
  have hy := y.isLt
  have h1 : Nat.mod (Nat.sub (Nat.add (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w)) (Nat.pow 2 w)) y.toNat) (Nat.pow 2 w) =
      Nat.mod (Nat.add (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w)) (Nat.sub (Nat.pow 2 w) y.toNat)) (Nat.pow 2 w) := by
    congr 1; omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : Nat.add (Nat.add x.toNat y.toNat) (Nat.sub (Nat.pow 2 w) y.toNat) = Nat.add x.toNat (Nat.pow 2 w) := by omega
  rw [h2]
  have hm : Nat.mod (Nat.add x.toNat (Nat.mul (Nat.pow 2 w) 1)) (Nat.pow 2 w) = Nat.mod x.toNat (Nat.pow 2 w) :=
    Nat.add_mul_mod_self_left x.toNat 1 (Nat.pow 2 w)
  rw [Nat.mul_one] at hm
  rw [hm]
  exact Nat.mod_eq_of_lt hx

theorem BitVec.add_sub_cancel_right {w : Nat} (x y : BitVec w) : BitVec.sub (BitVec.add x y) y = x :=
  BitVec.add_sub_cancel x y

theorem BitVec.add_sub_cancel_left {w : Nat} (x y : BitVec w) : BitVec.sub (BitVec.add x y) x = y := by
  rw [BitVec.add_comm]
  exact BitVec.add_sub_cancel y x

theorem BitVec.getLsbD_of_ge {w : Nat} (x : BitVec w) (i : Nat) (ge : Nat.le w i) : x.getLsbD i = Bool.false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (@Nat.pow_le_pow_right 2 rfl w i ge))

theorem BitVec.getLsbD_setWidth {n : Nat} (m : Nat) (x : BitVec n) (i : Nat) :
    (BitVec.truncate m x).getLsbD i = Bool.and (decide (Nat.lt i m)) (x.getLsbD i) :=
  BitVec.getLsbD_truncate

def BitVec.cast {n m : Nat} (eq : n = m) (x : BitVec n) : BitVec m :=
  BitVec.mk x.toNat (eq ▸ x.isLt)

theorem BitVec.getLsbD_cast {w v i : Nat} (h : w = v) (x : BitVec w) :
    (BitVec.cast h x).getLsbD i = x.getLsbD i := by
  cases h; rfl

theorem BitVec.getLsbD_eq_getElem {w : Nat} {x : BitVec w} {i : Nat} (h : Nat.lt i w) :
    x.getLsbD i = x.getLsbD i := rfl

theorem BitVec.msb_zero {w : Nat} : (BitVec.ofNat w 0).msb = Bool.false := by
  dsimp only [BitVec.msb]
  exact BitVec.getLsbD_zero

theorem BitVec.toInt_add {w : Nat} (x y : BitVec w) :
    (BitVec.add x y).toInt = Int.bmod (Int.add x.toInt y.toInt) (Nat.pow 2 w) := by
  have heq : BitVec.add x y = BitVec.ofInt w (Int.add x.toInt y.toInt) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofInt]
    have hp : Nat.lt 0 (Nat.pow 2 w) := Nat.two_pow_pos w
    have hdm : Nat.add (Nat.mul (Nat.pow 2 w) (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w)) = Nat.add x.toNat y.toNat :=
      Nat.div_add_mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w)
    have hdm_i : Int.add (Int.mul (Int.ofNat (Nat.pow 2 w)) (Int.ofNat (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w)))) (Int.ofNat (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) = Int.add (Int.ofNat x.toNat) (Int.ofNat y.toNat) := by
      have h1 : Int.ofNat (Nat.add (Nat.mul (Nat.pow 2 w) (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) = Int.ofNat (Nat.add x.toNat y.toNat) :=
        congrArg Int.ofNat hdm
      rw [Int.ofNat_add, Int.ofNat_mul, Int.ofNat_add] at h1
      exact h1
    have hmod_nat : Int.mod (Int.add x.toInt y.toInt) (Int.ofNat (Nat.pow 2 w)) = Int.ofNat (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w)) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
      have hr0 : Int.le (Int.ofNat 0) (Int.ofNat (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) := Int.natCast_nonneg _
      have hrl : Int.lt (Int.ofNat (Nat.mod (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) (Int.ofNat (Nat.pow 2 w)) := Nat.mod_lt (Nat.add x.toNat y.toNat) hp
      by_cases hx : Nat.lt (Nat.mul 2 x.toNat) (Nat.pow 2 w)
      · rw [if_pos hx]
        by_cases hy : Nat.lt (Nat.mul 2 y.toNat) (Nat.pow 2 w)
        · rw [if_pos hy]
          exact Int.emod_eq_of_exists_mul (Int.ofNat (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) hp hr0 hrl (Eq.symm hdm_i)
        · rw [if_neg hy]
          apply Int.emod_eq_of_exists_mul (Int.sub (Int.ofNat (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) (Int.ofNat 1)) hp hr0 hrl
          rw [Int.mul_sub, Int.mul_one]
          omega
      · rw [if_neg hx]
        by_cases hy : Nat.lt (Nat.mul 2 y.toNat) (Nat.pow 2 w)
        · rw [if_pos hy]
          apply Int.emod_eq_of_exists_mul (Int.sub (Int.ofNat (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) (Int.ofNat 1)) hp hr0 hrl
          rw [Int.mul_sub, Int.mul_one]
          omega
        · rw [if_neg hy]
          apply Int.emod_eq_of_exists_mul (Int.sub (Int.ofNat (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w))) (Int.ofNat 2)) hp hr0 hrl
          rw [Int.mul_sub]
          have h2m : Int.mul (Int.ofNat (Nat.pow 2 w)) (Int.ofNat 2) = Int.add (Int.ofNat (Nat.pow 2 w)) (Int.ofNat (Nat.pow 2 w)) := by
            rw [← Int.ofNat_mul, ← Int.ofNat_add]; congr 1; omega
          rw [h2m]
          omega
    rw [hmod_nat, Int.toNat_ofNat]
  rw [heq, BitVec.toInt_ofInt]

theorem BitVec.zero_shiftLeft {w : Nat} (n : Nat) :
    BitVec.shiftLeft (BitVec.ofNat w 0) n = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_mod]

theorem BitVec.mul_comm {w : Nat} (x y : BitVec w) : BitVec.mul x y = BitVec.mul y x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, Nat.mul_comm]

theorem BitVec.mul_assoc {w : Nat} (x y z : BitVec w) :
    BitVec.mul (BitVec.mul x y) z = BitVec.mul x (BitVec.mul y z) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod x.toNat (Nat.mod (Nat.mul y.toNat z.toNat) (Nat.pow 2 w)), Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_assoc]

theorem BitVec.zero_mul {w : Nat} (x : BitVec w) : BitVec.mul (BitVec.ofNat w 0) x = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]

theorem BitVec.mul_zero {w : Nat} (x : BitVec w) : BitVec.mul x (BitVec.ofNat w 0) = BitVec.ofNat w 0 := by
  rw [BitVec.mul_comm]
  exact BitVec.zero_mul x

theorem BitVec.neg_neg {w : Nat} (x : BitVec w) : BitVec.neg (BitVec.neg x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_neg]
  have hx := x.isLt
  have hms : Nat.mod (Nat.pow 2 w) (Nat.pow 2 w) = 0 := by
    have h1 : Nat.mod (Nat.mul (Nat.pow 2 w) 1) (Nat.pow 2 w) = 0 := Nat.mul_mod_right (Nat.pow 2 w) 1
    rw [Nat.mul_one] at h1
    exact h1
  by_cases h0 : x.toNat = 0
  · rw [h0, Nat.sub_zero, hms, Nat.sub_zero, hms]
    omega
  · have hlt : Nat.lt (Nat.sub (Nat.pow 2 w) x.toNat) (Nat.pow 2 w) := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : Nat.sub (Nat.pow 2 w) (Nat.sub (Nat.pow 2 w) x.toNat) = x.toNat := by omega
    rw [hsub, Nat.mod_eq_of_lt hx]
    rfl

theorem BitVec.neg_add {w : Nat} (x y : BitVec w) :
    BitVec.neg (BitVec.add x y) = BitVec.sub (BitVec.neg x) y := by
  have h0 : BitVec.add (BitVec.add x y) (BitVec.add (BitVec.neg x) (BitVec.neg y)) = BitVec.ofNat w 0 := by
    rw [BitVec.add_assoc, ← BitVec.add_assoc y, BitVec.add_comm y (BitVec.neg x),
        BitVec.add_assoc (BitVec.neg x), ← BitVec.sub_eq_add_neg, BitVec.sub_self,
        BitVec.add_zero, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
  have h1 := congrArg (BitVec.add (BitVec.neg (BitVec.add x y))) h0
  rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.neg (BitVec.add x y)),
      ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add, BitVec.add_zero] at h1
  rw [BitVec.sub_eq_add_neg]
  exact h1.symm

def BitVec.ofNatLT {w : Nat} (n : Nat) (h : Nat.lt n (Nat.pow 2 w)) : BitVec w :=
  BitVec.mk n h

def BitVec.ofNatLt {w : Nat} (n : Nat) (h : Nat.lt n (Nat.pow 2 w)) : BitVec w :=
  BitVec.mk n h

def UInt8.toBitVec (a : UInt8) : BitVec 8 := BitVec.ofNat 8 a.toNat
def UInt16.toBitVec (a : UInt16) : BitVec 16 := BitVec.ofNat 16 a.toNat
def UInt32.toBitVec (a : UInt32) : BitVec 32 := BitVec.ofNat 32 a.toNat
def UInt64.toBitVec (a : UInt64) : BitVec 64 := BitVec.ofNat 64 a.toNat

def BitVec.cons {w : Nat} (a : Bool) (x : BitVec w) : BitVec (Nat.succ w) :=
  BitVec.ofNat (Nat.succ w) (Nat.add (Nat.mul (if a then 1 else 0) (Nat.pow 2 w)) x.toNat)

theorem BitVec.sdiv_zero {w : Nat} (x : BitVec w) :
    BitVec.sdiv x (BitVec.ofNat w 0) = BitVec.ofNat w 0 := by
  dsimp only [BitVec.sdiv]
  have h0 : (BitVec.ofNat w 0).toInt = Int.ofNat 0 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.zero_mod]
    have hlt : Nat.lt (Nat.mul 2 0) (Nat.pow 2 w) := by
      have hp := Nat.two_pow_pos w
      omega
    simp [hlt]
  rw [h0, Int.tdiv_zero]
  rfl

theorem BitVec.cons_msb_setWidth {w : Nat} (x : BitVec (Nat.succ w)) :
    BitVec.cons x.msb (BitVec.truncate w x) = x := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.cons, BitVec.truncate]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx := x.isLt
  have hp : Nat.pow 2 (Nat.succ w) = Nat.mul 2 (Nat.pow 2 w) := Nat.pow_succ' 2 w
  have hm : x.msb = decide (Nat.le (Nat.pow 2 w) x.toNat) := by
    dsimp only [BitVec.msb, BitVec.getMsbD, BitVec.getLsbD]
    have hsub : Nat.sub (Nat.sub (Nat.succ w) 1) 0 = w := by omega
    rw [hsub]
    dsimp only [Nat.testBit]
    have hd : Nat.div x.toNat (Nat.pow 2 w) = if Nat.le (Nat.pow 2 w) x.toNat then 1 else 0 := by
      by_cases hge : Nat.le (Nat.pow 2 w) x.toNat
      · simp [hge]
        have h1 : Nat.le 1 (Nat.div x.toNat (Nat.pow 2 w)) := by
          apply Nat.le_div_of_mul_le (Nat.two_pow_pos w)
          rw [Nat.mul_one]
          exact hge
        have h2 : Nat.lt (Nat.div x.toNat (Nat.pow 2 w)) 2 :=
          Nat.div_lt_of_lt_mul hx
        omega
      · simp [hge]
        apply Nat.div_eq_of_lt
        omega
    by_cases hge : Nat.le (Nat.pow 2 w) x.toNat
    · simp [hge, hd]
    · simp [hge, hd]
  rw [hm]
  by_cases hge : Nat.le (Nat.pow 2 w) x.toNat
  · simp [hge]
    have hmod : Nat.mod x.toNat (Nat.pow 2 w) = Nat.sub x.toNat (Nat.pow 2 w) := by
      have h1 : x.toNat = Nat.add (Nat.sub x.toNat (Nat.pow 2 w)) (Nat.mul (Nat.pow 2 w) 1) := by
        rw [Nat.mul_one]; omega
      have h2 := Nat.add_mul_mod_self_left (Nat.sub x.toNat (Nat.pow 2 w)) 1 (Nat.pow 2 w)
      exact Eq.trans (congrArg (fun k => Nat.mod k (Nat.pow 2 w)) h1) (Eq.trans h2 (Nat.mod_eq_of_lt (by omega)))
    rw [hmod]
    have hsum : Nat.add (Nat.pow 2 w) (Nat.sub x.toNat (Nat.pow 2 w)) = x.toNat := by omega
    rw [hsum]
    exact Nat.mod_eq_of_lt hx
  · simp [hge]
    have hmod : Nat.mod x.toNat (Nat.pow 2 w) = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact Nat.mod_eq_of_lt hx

theorem Nat.mod_mul_right_mod (a m k : Nat) : Nat.mod (Nat.mod a (Nat.mul m k)) m = Nat.mod a m := by
  have h1 := Nat.div_add_mod a (Nat.mul m k)
  rw [Nat.mul_assoc, Nat.add_comm] at h1
  have h2 := Nat.add_mul_mod_self_left (Nat.mod a (Nat.mul m k)) (Nat.mul k (Nat.div a (Nat.mul m k))) m
  rw [h1] at h2
  exact Eq.symm h2

theorem BitVec.setWidth_neg {w v : Nat} (h : Nat.le w v) (x : BitVec v) :
    BitVec.truncate w (BitVec.neg x) = BitVec.neg (BitVec.truncate w x) := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.toNat_neg, BitVec.toNat_ofNat]
  have hdvd : Nat.pow 2 v = Nat.mul (Nat.pow 2 w) (Nat.pow 2 (Nat.sub v w)) := by
    rw [← Nat.pow_add]
    have heq : Nat.add w (Nat.sub v w) = v := by omega
    rw [heq]
  have h1 : Nat.mod (Nat.mod (Nat.sub (Nat.pow 2 v) x.toNat) (Nat.pow 2 v)) (Nat.pow 2 w) =
      Nat.mod (Nat.sub (Nat.pow 2 v) x.toNat) (Nat.pow 2 w) := by
    rw [hdvd]
    exact Nat.mod_mul_right_mod _ _ _
  rw [h1]
  have hx := x.isLt
  have h2 : Nat.mod (Nat.add (Nat.sub (Nat.pow 2 v) x.toNat) (Nat.mod x.toNat (Nat.pow 2 w))) (Nat.pow 2 w) = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : Nat.add (Nat.sub (Nat.pow 2 v) x.toNat) x.toNat = Nat.pow 2 v := by omega
    rw [hsum, hdvd]
    exact Nat.mul_mod_right _ _
  have h3 : Nat.mod (Nat.add (Nat.sub (Nat.pow 2 w) (Nat.mod x.toNat (Nat.pow 2 w))) (Nat.mod x.toNat (Nat.pow 2 w))) (Nat.pow 2 w) = 0 := by
    have hmlt : Nat.lt (Nat.mod x.toNat (Nat.pow 2 w)) (Nat.pow 2 w) := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hsum : Nat.add (Nat.sub (Nat.pow 2 w) (Nat.mod x.toNat (Nat.pow 2 w))) (Nat.mod x.toNat (Nat.pow 2 w)) = Nat.pow 2 w := by omega
    rw [hsum]
    have hself := Nat.mul_mod_right (Nat.pow 2 w) 1
    rw [Nat.mul_one] at hself
    exact hself
  have hmod1 : Nat.lt (Nat.mod (Nat.sub (Nat.pow 2 v) x.toNat) (Nat.pow 2 w)) (Nat.pow 2 w) :=
    Nat.mod_lt _ (Nat.two_pow_pos w)
  have hmod2 : Nat.lt (Nat.mod (Nat.sub (Nat.pow 2 w) (Nat.mod x.toNat (Nat.pow 2 w))) (Nat.pow 2 w)) (Nat.pow 2 w) :=
    Nat.mod_lt _ (Nat.two_pow_pos w)
  have hmlt : Nat.lt (Nat.mod x.toNat (Nat.pow 2 w)) (Nat.pow 2 w) := Nat.mod_lt _ (Nat.two_pow_pos w)
  rw [Nat.add_mod] at h2 h3
  have hm_m : Nat.mod (Nat.mod x.toNat (Nat.pow 2 w)) (Nat.pow 2 w) = Nat.mod x.toNat (Nat.pow 2 w) := Nat.mod_mod _ _
  rw [hm_m] at h2 h3
  have hcase : ∀ (a b m : Nat), Nat.lt a m → Nat.lt b m → Nat.mod (Nat.add a b) m = 0 →
      (a = 0 ∧ b = 0) ∨ Nat.add a b = m := by
    intro a b m ha hb hm0
    by_cases hlt : Nat.lt (Nat.add a b) m
    · rw [Nat.mod_eq_of_lt hlt] at hm0
      exact Or.inl ⟨by omega, by omega⟩
    · have hsub : Nat.lt (Nat.sub (Nat.add a b) m) m := by omega
      have hdecomp : Nat.add a b = Nat.add (Nat.sub (Nat.add a b) m) (Nat.mul m 1) := by rw [Nat.mul_one]; omega
      have hstep := Nat.add_mul_mod_self_left (Nat.sub (Nat.add a b) m) 1 m
      rw [← hdecomp, hm0] at hstep
      rw [Nat.mod_eq_of_lt hsub] at hstep
      exact Or.inr (by omega)
  have hc1 := hcase _ _ _ hmod1 hmlt h2
  have hc2 := hcase _ _ _ hmod2 hmlt h3
  cases hc1 with
  | inl h1l =>
    cases hc2 with
    | inl h2l => omega
    | inr h2r => omega
  | inr h1r =>
    cases hc2 with
    | inl h2l => omega
    | inr h2r => omega

theorem BitVec.carry_comm {w : Nat} (i : Nat) (x y : BitVec w) (c : Bool) :
    BitVec.carry i x y c = BitVec.carry i y x c := by
  dsimp only [BitVec.carry]
  rw [Nat.add_comm (Nat.mod x.toNat (Nat.pow 2 i)) (Nat.mod y.toNat (Nat.pow 2 i))]

theorem BitVec.ofBool_zeroExtend (w : Nat) (c : Bool) :
    BitVec.zeroExtend w (BitVec.ofBool c) = BitVec.ofNat w c.toNat := by
  cases c <;> rfl

theorem BitVec.getLsbD_ofBool (c : Bool) (i : Nat) :
    (BitVec.ofBool c).getLsbD i = Bool.and (decide (Nat.lt i 1)) c := by
  cases c with
  | false =>
    dsimp only [BitVec.ofBool]
    rw [BitVec.getLsbD_zero, Bool.and_false]
  | true =>
    dsimp only [BitVec.ofBool]
    rw [BitVec.getLsbD_ofNat, Nat.testBit_one, Bool.and_true]
    cases i with
    | zero => rfl
    | succ k => rfl

theorem BitVec.udiv_one {w : Nat} (x : BitVec w) :
    BitVec.udiv x (BitVec.ofNat w 1) = x := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.udiv]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  cases w with
  | zero =>
    have hx := x.isLt
    have h1 : Nat.pow 2 0 = 1 := rfl
    rw [h1] at hx
    have hx0 : x.toNat = 0 := by omega
    rw [hx0]
    rfl
  | succ k =>
    have hp : Nat.lt 1 (Nat.pow 2 (Nat.succ k)) := by
      have h2 := Nat.two_pow_pos k
      have hs : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
      omega
    rw [Nat.mod_eq_of_lt hp, Nat.div_one, Nat.mod_eq_of_lt x.isLt]
    rfl

theorem BitVec.umod_one {w : Nat} (x : BitVec w) :
    BitVec.umod x (BitVec.ofNat w 1) = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
  cases w with
  | zero =>
    have hx := x.isLt
    have h1 : Nat.pow 2 0 = 1 := rfl
    rw [h1] at hx
    have hx0 : x.toNat = 0 := by omega
    rw [hx0]
    rfl
  | succ k =>
    have hp : Nat.lt 1 (Nat.pow 2 (Nat.succ k)) := by
      have h2 := Nat.two_pow_pos k
      have hs : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
      omega
    rw [Nat.mod_eq_of_lt hp, Nat.mod_one]

theorem BitVec.carry_false_eq_msb_add {w : Nat} (x y : BitVec w) :
    BitVec.carry w x y Bool.false =
      (BitVec.add (BitVec.zeroExtend (Nat.succ w) x) (BitVec.zeroExtend (Nat.succ w) y)).msb := by
  have hx := x.isLt
  have hy := y.isLt
  have hp : Nat.pow 2 (Nat.succ w) = Nat.mul 2 (Nat.pow 2 w) := Nat.pow_succ' 2 w
  dsimp only [BitVec.carry, BitVec.msb, BitVec.getLsbD, BitVec.zeroExtend, BitVec.truncate]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx2 : Nat.lt x.toNat (Nat.pow 2 (Nat.succ w)) := by omega
  have hy2 : Nat.lt y.toNat (Nat.pow 2 (Nat.succ w)) := by omega
  rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2]
  have hsum : Nat.lt (Nat.add x.toNat y.toNat) (Nat.pow 2 (Nat.succ w)) := by omega
  rw [Nat.mod_eq_of_lt hsum]
  have hsub : Nat.sub (Nat.succ w) 1 = w := by omega
  rw [hsub]
  dsimp only [Nat.testBit]
  have hfalse : (if Bool.false = Bool.true then 1 else 0) = 0 := rfl
  rw [hfalse, Nat.add_zero]
  by_cases hge : Nat.le (Nat.pow 2 w) (Nat.add x.toNat y.toNat)
  · have hd : Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w) = 1 := by
      have h1 : Nat.le 1 (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w)) := by
        apply Nat.le_div_of_mul_le (Nat.two_pow_pos w)
        rw [Nat.mul_one]
        exact hge
      have h2 : Nat.lt (Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w)) 2 :=
        Nat.div_lt_of_lt_mul (by omega : Nat.lt (Nat.add x.toNat y.toNat) (Nat.mul (Nat.pow 2 w) 2))
      omega
    rw [decide_eq_true hge, hd]
    rfl
  · have hd : Nat.div (Nat.add x.toNat y.toNat) (Nat.pow 2 w) = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [decide_eq_false hge, hd]
    rfl

def BitVec.reverse {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.ofNat w (Nat.rec (motive := fun _ => Nat) 0
    (fun i acc => Nat.add (Nat.mul acc 2) (if x.getLsbD i then 1 else 0)) w)

theorem Nat.testBit_two_mul_add_bit (a : Nat) (b : Bool) (j : Nat) :
    Nat.testBit (Nat.add (Nat.mul a 2) (if b then 1 else 0)) j =
    Nat.rec (motive := fun _ => Bool) b (fun j' _ => Nat.testBit a j') j := by
  cases j with
  | zero =>
    dsimp only [Nat.testBit]
    cases b with
    | false =>
      have h : Nat.mod (Nat.div (Nat.add (Nat.mul a 2) 0) 1) 2 = 0 := by omega
      rw [h]; rfl
    | true =>
      have h : Nat.mod (Nat.div (Nat.add (Nat.mul a 2) 1) 1) 2 = 1 := by omega
      rw [h]; rfl
  | succ j' =>
    dsimp only [Nat.testBit]
    have hp : Nat.pow 2 (Nat.succ j') = Nat.mul 2 (Nat.pow 2 j') := by
      rw [Nat.mul_comm]
    rw [hp, ← Nat.div_div_eq_div_mul]
    cases b with
    | false =>
      have hd : Nat.div (Nat.add (Nat.mul a 2) 0) 2 = a := by omega
      rw [hd]; rfl
    | true =>
      have hd : Nat.div (Nat.add (Nat.mul a 2) 1) 2 = a := by omega
      rw [hd]; rfl

theorem BitVec.testBit_revLoop {w : Nat} (x : BitVec w) :
    ∀ (k j : Nat),
      Nat.testBit (Nat.rec (motive := fun _ => Nat) 0
        (fun i acc => Nat.add (Nat.mul acc 2) (if x.getLsbD i then 1 else 0)) k) j =
      Bool.and (decide (Nat.lt j k)) (x.getLsbD (Nat.sub (Nat.sub k 1) j)) := by
  intro k
  induction k with
  | zero =>
    intro j
    have hlt : ¬ Nat.lt j 0 := by omega
    rw [decide_eq_false hlt]
    dsimp only [Nat.testBit]
    have hd : Nat.div 0 (Nat.pow 2 j) = 0 := Nat.div_eq_of_lt (Nat.two_pow_pos j)
    rw [hd]; rfl
  | succ k ih =>
    intro j
    rw [Nat.testBit_two_mul_add_bit]
    cases j with
    | zero =>
      have hlt : Nat.lt 0 (Nat.succ k) := by omega
      rw [decide_eq_true hlt]; rfl
    | succ j' =>
      rw [ih j']
      have hsub : Nat.sub (Nat.sub (Nat.succ k) 1) (Nat.succ j') = Nat.sub (Nat.sub k 1) j' := by omega
      rw [hsub]

theorem BitVec.getLsbD_reverse {w : Nat} (x : BitVec w) (i : Nat) :
    x.reverse.getLsbD i = Bool.and (decide (Nat.lt i w)) (x.getLsbD (Nat.sub (Nat.sub w 1) i)) := by
  dsimp only [BitVec.reverse]
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_revLoop]
  cases decide (Nat.lt i w) with
  | false => rfl
  | true => rfl

theorem Nat.mod_eq_of_mul_mod_eq (c inv M r n : Nat)
    (hinv : Nat.mod (Nat.mul inv c) M = 1)
    (h : Nat.mod (Nat.mul c n) M = r) :
    Nat.mod n M = Nat.mod (Nat.mul inv r) M := by
  have h1 : Nat.mod (Nat.mul inv (Nat.mul c n)) M = Nat.mod (Nat.mul inv r) M := by
    rw [Nat.mul_mod inv (Nat.mul c n) M, h, Nat.mul_mod inv r M]
    have hrm : Nat.mod r M = r := by
      rw [← h]
      exact Nat.mod_mod (Nat.mul c n) M
    rw [hrm]
  have h2 : Nat.mod (Nat.mul inv (Nat.mul c n)) M = Nat.mod n M := by
    rw [← Nat.mul_assoc, Nat.mul_mod (Nat.mul inv c) n M, hinv, Nat.one_mul, Nat.mod_mod]
  exact Eq.trans (Eq.symm h2) h1

theorem Int.add_right_comm (a b c : Int) : Int.add (Int.add a b) c = Int.add (Int.add a c) b := by
  omega

theorem Int.sub_emod_right (a b : Int) : Int.mod (Int.sub a b) b = Int.mod a b := by
  have h := Int.add_emod_right (Int.sub a b) b
  have h1 : Int.add (Int.sub a b) b = a := by omega
  rw [h1] at h
  exact h.symm

theorem Int.emod_add_bmod (x y : Int) (m : Nat) :
    Int.bmod (Int.add (Int.mod x (Int.ofNat m)) y) m = Int.bmod (Int.add x y) m := by
  rw [Int.bmod_def, Int.bmod_def]
  have h : Int.mod (Int.add (Int.mod x (Int.ofNat m)) y) (Int.ofNat m) = Int.mod (Int.add x y) (Int.ofNat m) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [h]

theorem Int.sub_bmod_right (a : Int) (m : Nat) :
    Int.bmod (Int.sub a (Int.ofNat m)) m = Int.bmod a m := by
  rw [Int.bmod_def, Int.bmod_def, Int.sub_emod_right]

theorem Int64.add_sub_cancel (x y : Int64) : (x + y) - y = x := by
  cases x with
  | ofInt a =>
    cases y with
    | ofInt b =>
      change Int64.ofInt (Int.sub (Int.add a b) b) = Int64.ofInt a
      exact congrArg Int64.ofInt (by omega)

theorem Int64.sub_add_cancel (x y : Int64) : (x - y) + y = x := by
  cases x with
  | ofInt a =>
    cases y with
    | ofInt b =>
      change Int64.ofInt (Int.add (Int.sub a b) b) = Int64.ofInt a
      exact congrArg Int64.ofInt (by omega)

theorem Int64.sub_self (x : Int64) : x - x = 0 := by
  cases x with
  | ofInt a =>
    change Int64.ofInt (Int.sub a a) = Int64.ofInt (Int.ofNat 0)
    exact congrArg Int64.ofInt (by omega)

theorem Int64.mul_zero (x : Int64) : x * 0 = 0 := by
  cases x with
  | ofInt a =>
    change Int64.ofInt (Int.mul a (Int.ofNat 0)) = Int64.ofInt (Int.ofNat 0)
    exact congrArg Int64.ofInt (Int.mul_zero a)

theorem Int64.mul_one (x : Int64) : x * 1 = x := by
  cases x with
  | ofInt a =>
    change Int64.ofInt (Int.mul a (Int.ofNat 1)) = Int64.ofInt a
    exact congrArg Int64.ofInt (Int.mul_one a)

theorem Int64.neg_neg (x : Int64) : -(-x) = x := by
  cases x with
  | ofInt a =>
    change Int64.ofInt (Int.neg (Int.neg a)) = Int64.ofInt a
    exact congrArg Int64.ofInt (by omega)

theorem Int64.mul_comm (x y : Int64) : x * y = y * x := by
  cases x with
  | ofInt a =>
    cases y with
    | ofInt b =>
      change Int64.ofInt (Int.mul a b) = Int64.ofInt (Int.mul b a)
      exact congrArg Int64.ofInt (Int.mul_comm a b)

theorem Nat.div_eq_ite (x y : Nat) :
    Nat.div x y = if Nat.lt 0 y ∧ Nat.le y x then Nat.add (Nat.div (Nat.sub x y) y) 1 else 0 := by
  by_cases h : Nat.lt 0 y ∧ Nat.le y x
  · rw [if_pos h]
    cases h with
    | intro hpos hle =>
      have h1 := Nat.div_add_mod x y
      have hr1 := Nat.mod_lt x hpos
      have h2 := Nat.div_add_mod (Nat.sub x y) y
      have hr2 := Nat.mod_lt (Nat.sub x y) hpos
      have hm1 : Nat.lt (Nat.sub x y) (Nat.mul y (Nat.div x y)) := by
        have hlt : Nat.lt x (Nat.add (Nat.mul y (Nat.div x y)) y) := by omega
        omega
      have hlt_q2 : Nat.lt (Nat.div (Nat.sub x y) y) (Nat.div x y) := Nat.div_lt_of_lt_mul hm1
      have hm2 : Nat.lt x (Nat.mul y (Nat.add (Nat.div (Nat.sub x y) y) 2)) := by
        rw [Nat.mul_add]
        omega
      have hlt_q1 : Nat.lt (Nat.div x y) (Nat.add (Nat.div (Nat.sub x y) y) 2) := Nat.div_lt_of_lt_mul hm2
      omega
  · rw [if_neg h]
    by_cases hpos : Nat.lt 0 y
    · have hlt : Nat.lt x y := by omega
      exact Nat.div_eq_of_lt hlt
    · have hy0 : y = 0 := by omega
      rw [hy0]; exact Nat.div_zero x

theorem BitVec.add_comm_l37 {w : Nat} (x y : BitVec w) : x + y = y + x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, Nat.add_comm]

theorem BitVec.add_assoc_l37 {w : Nat} (x y z : BitVec w) : (x + y) + z = x + (y + z) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod x.toNat (Nat.mod (Nat.add y.toNat z.toNat) (Nat.pow 2 w)), Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

theorem BitVec.add_zero_l37 {w : Nat} (x : BitVec w) : x + 0 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  change (x.toNat + (BitVec.ofNat w 0).toNat) % 2 ^ w = x.toNat
  rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt x.isLt

theorem BitVec.left_distrib_l37 {w : Nat} (x y z : BitVec w) : x * (y + z) = x * y + x * z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
  rw [Nat.mul_mod x.toNat (Nat.mod (Nat.add y.toNat z.toNat) (Nat.pow 2 w)), Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.mul_add]

theorem BitVec.right_distrib_l37 {w : Nat} (x y z : BitVec w) : (x + y) * z = x * z + y * z := by
  rw [BitVec.mul_comm, BitVec.left_distrib_l37, BitVec.mul_comm z x, BitVec.mul_comm z y]

theorem BitVec.sub_eq_add_neg_l37 {w : Nat} (x y : BitVec w) : x - y = x + (-y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg]
  rw [Nat.add_mod x.toNat, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

theorem BitVec.neg_add_cancel_l37 {w : Nat} (x : BitVec w) : (-x) + x = 0 := by
  rw [BitVec.add_comm_l37, ← BitVec.sub_eq_add_neg_l37]
  exact BitVec.sub_self x

theorem BitVec.add_neg_cancel_l37 {w : Nat} (x : BitVec w) : x + (-x) = 0 := by
  rw [← BitVec.sub_eq_add_neg_l37]
  exact BitVec.sub_self x

theorem BitVec.ofNat_succ_l37 {w : Nat} (n : Nat) :
    BitVec.ofNat w (Nat.succ n) = BitVec.add (BitVec.ofNat w n) (BitVec.ofNat w 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

instance Lean.Grind.instNatModuleBitVec (w : Nat) : Lean.Grind.NatModule (BitVec w) where
  toZero := ⟨BitVec.ofNat w 0⟩
  toAdd := ⟨BitVec.add⟩
  toHSMul := ⟨fun n x => BitVec.mul (BitVec.ofNat w n) x⟩
  add_zero := BitVec.add_zero_l37
  zero_add := BitVec.zero_add
  add_comm := BitVec.add_comm_l37
  add_assoc := BitVec.add_assoc_l37
  zero_nsmul := fun x => BitVec.zero_mul x
  succ_nsmul := fun n x => by
    change BitVec.mul (BitVec.ofNat w (Nat.succ n)) x = BitVec.add (BitVec.mul (BitVec.ofNat w n) x) x
    rw [BitVec.ofNat_succ_l37, BitVec.right_distrib_l37, BitVec.one_mul]

instance Lean.Grind.instSemiringBitVec (w : Nat) : Lean.Grind.Semiring (BitVec w) where
  toNatModule := Lean.Grind.instNatModuleBitVec w
  toMul := ⟨BitVec.mul⟩
  toOne := ⟨BitVec.ofNat w 1⟩
  toOfNat := fun n => ⟨BitVec.ofNat w n⟩
  mul_assoc := BitVec.mul_assoc
  one_mul := BitVec.one_mul
  mul_one := BitVec.mul_one
  zero_mul := BitVec.zero_mul
  mul_zero := BitVec.mul_zero
  left_distrib := BitVec.left_distrib_l37
  right_distrib := BitVec.right_distrib_l37
  ofNat_zero := rfl
  ofNat_one := rfl
  ofNat_succ := fun n => BitVec.ofNat_succ_l37 n

instance Lean.Grind.instRingBitVec (w : Nat) : Lean.Grind.Ring (BitVec w) where
  toSemiring := Lean.Grind.instSemiringBitVec w
  toSub := ⟨BitVec.sub⟩
  toNeg := ⟨BitVec.neg⟩
  sub_eq_add_neg := BitVec.sub_eq_add_neg_l37
  neg_add_cancel := BitVec.neg_add_cancel_l37
  add_neg_cancel := BitVec.add_neg_cancel_l37

instance Lean.Grind.instCommRingBitVec (w : Nat) : Lean.Grind.CommRing (BitVec w) where
  toRing := Lean.Grind.instRingBitVec w
  mul_comm := BitVec.mul_comm

instance Lean.Grind.instIntModuleBitVec (w : Nat) : Lean.Grind.IntModule (BitVec w) where
  toNatModule := Lean.Grind.instNatModuleBitVec w
  toNeg := ⟨BitVec.neg⟩
  toSub := ⟨BitVec.sub⟩
  sub_eq_add_neg := BitVec.sub_eq_add_neg_l37
  neg_add_cancel := BitVec.neg_add_cancel_l37
  add_neg_cancel := BitVec.add_neg_cancel_l37

instance Lean.Grind.instCommSemiringBitVec (w : Nat) : Lean.Grind.CommSemiring (BitVec w) where
  toSemiring := Lean.Grind.instSemiringBitVec w
  mul_comm := BitVec.mul_comm

theorem UInt8.ofBitVec_ofNat (n : Nat) : UInt8.ofBitVec (BitVec.ofNat 8 n) = UInt8.ofNat (n % 2 ^ 8) :=
  congrArg UInt8.ofNat (@BitVec.toNat_ofNat 8 n)

theorem UInt16.ofBitVec_ofNat (n : Nat) : UInt16.ofBitVec (BitVec.ofNat 16 n) = UInt16.ofNat (n % 2 ^ 16) :=
  congrArg UInt16.ofNat (@BitVec.toNat_ofNat 16 n)

theorem UInt32.ofBitVec_ofNat (n : Nat) : UInt32.ofBitVec (BitVec.ofNat 32 n) = UInt32.ofNat (n % 2 ^ 32) :=
  congrArg UInt32.ofNat (@BitVec.toNat_ofNat 32 n)

theorem UInt64.ofBitVec_ofNat (n : Nat) : UInt64.ofBitVec (BitVec.ofNat 64 n) = UInt64.ofNat (n % 2 ^ 64) :=
  congrArg UInt64.ofNat (@BitVec.toNat_ofNat 64 n)

theorem USize.ofBitVec_ofNat (n : Nat) : USize.ofBitVec (BitVec.ofNat 64 n) = USize.ofNat (n % 2 ^ 64) :=
  congrArg USize.ofNat (@BitVec.toNat_ofNat 64 n)

def Int.gcd (a b : Int) : Nat := Nat.gcd a.natAbs b.natAbs
