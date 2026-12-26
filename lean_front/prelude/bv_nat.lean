-- lean_front/prelude/bv_nat.lean
-- 0-Axiom Constructive `Nat` Power, Div/Mod, `testBit`, Bitwise & `Int` ShiftRight Theorems.
-- Loaded lazily via `Elaborator.ensure_bv_prelude()` (0ms overhead for non-BitVec files; axioms = []).

theorem Nat.lt_of_le_of_lt {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.lt b c) : Nat.lt a c :=
  Nat.le_trans (Nat.succ_le_succ h1) h2

theorem Nat.mul_sub (a b c : Nat) : Nat.mul a (Nat.sub b c) = Nat.sub (Nat.mul a b) (Nat.mul a c) := by
  have hc : Nat.le c b ∨ Nat.lt b c := Nat.le_or_gt c b
  cases hc with
  | inl hcb =>
    have h1 : Nat.add (Nat.mul a (Nat.sub b c)) (Nat.mul a c) = Nat.mul a b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcb]
    rw [← h1, Nat.add_sub_cancel]
  | inr hbc =>
    have hle : Nat.le b c := Nat.le_of_lt hbc
    rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero]
    rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left a hle)]

theorem Nat.mul_lt_mul_of_pos_right {a b c : Nat} (h : Nat.lt a b) (hc : Nat.lt 0 c) : Nat.lt (Nat.mul a c) (Nat.mul b c) := by
  have h1 : Nat.le (Nat.mul (Nat.succ a) c) (Nat.mul b c) := Nat.mul_le_mul_right c h
  rw [Nat.succ_mul] at h1
  have h2 : Nat.lt (Nat.mul a c) (Nat.add (Nat.mul a c) c) := Nat.add_le_add_left hc (Nat.mul a c)
  exact Nat.le_trans h2 h1

theorem Nat.mul_lt_mul_of_pos_left {a b c : Nat} (h : Nat.lt a b) (hc : Nat.lt 0 c) : Nat.lt (Nat.mul c a) (Nat.mul c b) := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact Nat.mul_lt_mul_of_pos_right h hc

theorem Nat.pow_succ' (a n : Nat) : Nat.pow a (Nat.succ n) = Nat.mul a (Nat.pow a n) := by
  dsimp only [Nat.pow]
  exact Nat.mul_comm (Nat.pow a n) a

theorem Nat.div_eq_of_lt {a b : Nat} (h : Nat.lt a b) : Nat.div a b = 0 := by
  have hb : Nat.lt 0 b := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le a)) h
  have h1 : Nat.lt (Nat.div a b) 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_one]; exact h)
  have h2 : Nat.le (Nat.div a b) 0 := Nat.le_of_succ_le_succ h1
  exact Nat.le_antisymm h2 (Nat.zero_le (Nat.div a b))

theorem Nat.mod_eq_sub (a b : Nat) : Nat.mod a b = Nat.sub a (Nat.mul b (Nat.div a b)) := rfl

theorem Nat.mod_eq_of_lt {a b : Nat} (h : Nat.lt a b) : Nat.mod a b = a := by
  rw [Nat.mod_eq_sub, Nat.div_eq_of_lt h, Nat.mul_zero, Nat.sub_zero]

theorem Nat.div_lt_iff_lt_mul {a b c : Nat} (hb : Nat.lt 0 b) : Iff (Nat.lt (Nat.div a b) c) (Nat.lt a (Nat.mul c b)) := by
  constructor
  · intro h
    have h1 : Nat.le (Nat.succ (Nat.div a b)) c := h
    have h2 : Nat.le (Nat.mul b (Nat.succ (Nat.div a b))) (Nat.mul b c) := Nat.mul_le_mul_left b h1
    rw [Nat.mul_comm c b]
    exact Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ a b hb) h2
  · intro h
    rw [Nat.mul_comm c b] at h
    exact Nat.div_lt_of_lt_mul h

theorem Nat.add_mul_div_left (x y : Nat) {z : Nat} (hz : Nat.lt 0 z) : Nat.div (Nat.add x (Nat.mul z y)) z = Nat.add (Nat.div x z) y := by
  apply Nat.le_antisymm
  · have h1 : Nat.lt x (Nat.mul z (Nat.succ (Nat.div x z))) := Nat.lt_mul_div_succ x z hz
    have h2 : Nat.lt (Nat.add x (Nat.mul z y)) (Nat.mul z (Nat.succ (Nat.add (Nat.div x z) y))) := by
      rw [← Nat.succ_add, Nat.mul_add, Nat.add_comm (Nat.mul z (Nat.succ (Nat.div x z))) (Nat.mul z y)]
      rw [Nat.add_comm x (Nat.mul z y)]
      exact Nat.add_le_add_left h1 (Nat.mul z y)
    have h3 : Nat.lt (Nat.div (Nat.add x (Nat.mul z y)) z) (Nat.succ (Nat.add (Nat.div x z) y)) :=
      Nat.div_lt_of_lt_mul h2
    exact Nat.le_of_succ_le_succ h3
  · apply Nat.le_div_of_mul_le hz
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.div_mul_le x z) (Nat.mul z y)

theorem Nat.add_mul_mod_self_left (x y z : Nat) : Nat.mod (Nat.add x (Nat.mul z y)) z = Nat.mod x z := by
  cases z with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ k =>
    have hz : Nat.lt 0 (Nat.succ k) := rfl
    rw [Nat.mod_eq_sub, Nat.mod_eq_sub]
    rw [Nat.add_mul_div_left x y hz, Nat.mul_add]
    have hle : Nat.le (Nat.mul (Nat.succ k) (Nat.div x (Nat.succ k))) x := Nat.div_mul_le x (Nat.succ k)
    have h1 : Nat.add (Nat.sub x (Nat.mul (Nat.succ k) (Nat.div x (Nat.succ k)))) (Nat.add (Nat.mul (Nat.succ k) (Nat.div x (Nat.succ k))) (Nat.mul (Nat.succ k) y)) = Nat.add x (Nat.mul (Nat.succ k) y) := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel hle]
    rw [← h1, Nat.add_sub_cancel]

theorem Nat.mul_add_div {m : Nat} (H : Nat.lt 0 m) (x y : Nat) :
    Nat.div (Nat.add (Nat.mul m x) y) m = Nat.add x (Nat.div y m) := by
  rw [Nat.add_comm (Nat.mul m x) y, Nat.add_mul_div_left y x H, Nat.add_comm]

theorem Nat.add_mul_div_right (x y : Nat) {z : Nat} (H : Nat.lt 0 z) :
    Nat.div (Nat.add x (Nat.mul y z)) z = Nat.add (Nat.div x z) y := by
  rw [Nat.mul_comm y z]
  exact Nat.add_mul_div_left x y H

theorem Nat.add_div_right (x : Nat) {z : Nat} (H : Nat.lt 0 z) :
    Nat.div (Nat.add x z) z = Nat.add (Nat.div x z) 1 := by
  have h1 : Nat.add x z = Nat.add x (Nat.mul 1 z) := by rw [Nat.one_mul]
  rw [h1, Nat.add_mul_div_right x 1 H]

theorem Nat.mul_add_mod (a b c : Nat) :
    Nat.mod (Nat.add (Nat.mul a b) c) a = Nat.mod c a := by
  rw [Nat.add_comm (Nat.mul a b) c, Nat.add_mul_mod_self_left]

theorem Nat.add_mul_mod_self_right (x y z : Nat) :
    Nat.mod (Nat.add x (Nat.mul y z)) z = Nat.mod x z := by
  rw [Nat.mul_comm y z]
  exact Nat.add_mul_mod_self_left x y z

theorem Nat.mul_mod_right (m n : Nat) : Nat.mod (Nat.mul m n) m = 0 := by
  rw [← Nat.zero_add (Nat.mul m n), Nat.add_mul_mod_self_left, Nat.zero_mod]

theorem Nat.mul_mod_left (m n : Nat) : Nat.mod (Nat.mul m n) n = 0 := by
  rw [Nat.mul_comm]; exact Nat.mul_mod_right n m

theorem Nat.add_mod (a b n : Nat) : Nat.mod (Nat.add a b) n = Nat.mod (Nat.add (Nat.mod a n) (Nat.mod b n)) n := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have h : Nat.add a b = Nat.add (Nat.add (Nat.mod a n) (Nat.mod b n)) (Nat.mul n (Nat.add (Nat.div a n) (Nat.div b n))) := by
    have h1 : Nat.add a b = Nat.add (Nat.add (Nat.mul n (Nat.div a n)) (Nat.mod a n)) (Nat.add (Nat.mul n (Nat.div b n)) (Nat.mod b n)) := by
      rw [ha, hb]
    rw [h1, Nat.mul_add]; omega
  rw [h, Nat.add_mul_mod_self_left]

theorem Nat.mul_mod (a b n : Nat) : Nat.mod (Nat.mul a b) n = Nat.mod (Nat.mul (Nat.mod a n) (Nat.mod b n)) n := by
  have h1 : Nat.mul a b = Nat.add (Nat.mul (Nat.mod a n) b) (Nat.mul n (Nat.mul (Nat.div a n) b)) := by
    have ha := Nat.div_add_mod a n
    have h2 : Nat.mul a b = Nat.mul (Nat.add (Nat.mul n (Nat.div a n)) (Nat.mod a n)) b := by rw [ha]
    rw [h2, Nat.add_mul, Nat.mul_assoc, Nat.add_comm]
  rw [h1, Nat.add_mul_mod_self_left]
  have h3 : Nat.mul (Nat.mod a n) b = Nat.add (Nat.mul (Nat.mod a n) (Nat.mod b n)) (Nat.mul n (Nat.mul (Nat.mod a n) (Nat.div b n))) := by
    have hb := Nat.div_add_mod b n
    have h4 : Nat.mul (Nat.mod a n) b = Nat.mul (Nat.mod a n) (Nat.add (Nat.mul n (Nat.div b n)) (Nat.mod b n)) := by rw [hb]
    rw [h4, Nat.mul_add, Nat.add_comm, ← Nat.mul_assoc, Nat.mul_comm (Nat.mod a n) n, Nat.mul_assoc]
  rw [h3, Nat.add_mul_mod_self_left]

theorem Nat.div_div_eq_div_mul (a b c : Nat) : Nat.div (Nat.div a b) c = Nat.div a (Nat.mul b c) := by
  cases b with
  | zero =>
    rw [Nat.zero_mul, Nat.div_zero, Nat.zero_div]
  | succ b' =>
    cases c with
    | zero =>
      rw [Nat.mul_zero, Nat.div_zero, Nat.div_zero]
    | succ c' =>
      have hb : Nat.lt 0 (Nat.succ b') := rfl
      have hc : Nat.lt 0 (Nat.succ c') := rfl
      have hbc : Nat.lt 0 (Nat.mul (Nat.succ b') (Nat.succ c')) := by
        have h1 : Nat.le (Nat.mul 1 1) (Nat.mul (Nat.succ b') (Nat.succ c')) :=
          Nat.le_trans (Nat.mul_le_mul_right 1 hb) (Nat.mul_le_mul_left (Nat.succ b') hc)
        exact h1
      apply Nat.le_antisymm
      · apply Nat.le_div_of_mul_le hbc
        rw [Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left (Nat.succ b') (Nat.div_mul_le (Nat.div a (Nat.succ b')) (Nat.succ c'))) (Nat.div_mul_le a (Nat.succ b'))
      · apply Nat.le_div_of_mul_le hc
        apply Nat.le_div_of_mul_le hb
        rw [← Nat.mul_assoc]
        exact Nat.div_mul_le a (Nat.mul (Nat.succ b') (Nat.succ c'))

theorem Nat.shiftLeft_eq (a b : Nat) : Nat.shl a b = Nat.mul a (Nat.pow 2 b) := by
  revert a
  induction b with
  | zero =>
    intro a
    rw [Nat.mul_one]; rfl
  | succ k ih =>
    intro a
    change Nat.shl (Nat.mul 2 a) k = Nat.mul a (Nat.pow 2 (Nat.succ k))
    rw [ih (Nat.mul 2 a), Nat.pow_succ', Nat.mul_comm 2 a, Nat.mul_assoc]

theorem Nat.shiftRight_eq_div_pow (a b : Nat) : Nat.shr a b = Nat.div a (Nat.pow 2 b) := rfl

theorem Nat.testBit_eq_decide_div_mod_eq (n i : Nat) : Nat.testBit n i = decide (Nat.mod (Nat.div n (Nat.pow 2 i)) 2 = 1) := rfl

theorem Nat.testBit_lt_two_pow {n i : Nat} (h : Nat.lt n (Nat.pow 2 i)) : Nat.testBit n i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; try rfl

theorem Nat.testBit_zero (i : Nat) : Nat.testBit 0 i = false :=
  Nat.testBit_lt_two_pow (Nat.two_pow_pos i)

theorem Nat.testBit_succ (n i : Nat) : Nat.testBit n (Nat.succ i) = Nat.testBit (Nat.div n 2) i := by
  dsimp only [Nat.testBit]
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]

theorem Nat.testBit_two_pow_sub_one (w i : Nat) : Nat.testBit (Nat.sub (Nat.pow 2 w) 1) i = decide (Nat.lt i w) := by
  by_cases h : Nat.lt i w
  · simp only [h, decide_true]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : Nat.mul (Nat.pow 2 i) (Nat.pow 2 (Nat.sub w i)) = Nat.pow 2 w := by
      rw [← Nat.pow_add, Nat.add_comm i, Nat.sub_add_cancel (Nat.le_of_lt h)]
    have h2i : Nat.lt 0 (Nat.pow 2 i) := Nat.two_pow_pos i
    have h2wi : Nat.le 1 (Nat.pow 2 (Nat.sub w i)) := Nat.two_pow_pos (Nat.sub w i)
    have hle_pow : Nat.le (Nat.pow 2 i) (Nat.pow 2 w) := @Nat.pow_le_pow_right 2 rfl _ _ (Nat.le_of_lt h)
    have hsplit : Nat.sub (Nat.pow 2 w) 1 = Nat.add (Nat.sub (Nat.pow 2 i) 1) (Nat.mul (Nat.pow 2 i) (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1)) := by
      rw [Nat.mul_sub, Nat.mul_one, h1]
      have hsum : Nat.add (Nat.add (Nat.sub (Nat.pow 2 i) 1) (Nat.sub (Nat.pow 2 w) (Nat.pow 2 i))) 1 = Nat.pow 2 w := by
        rw [Nat.add_comm (Nat.sub (Nat.pow 2 i) 1), Nat.add_assoc, Nat.sub_add_cancel h2i, Nat.sub_add_cancel hle_pow]
      exact Eq.trans (Nat.congr (fun t => Nat.sub t 1) (Eq.symm hsum)) (Nat.add_sub_cancel _ 1)
    have hlt_sub : Nat.lt (Nat.sub (Nat.pow 2 i) 1) (Nat.pow 2 i) := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ h2i, Nat.div_eq_of_lt hlt_sub, Nat.zero_add]
    have hge2 : Nat.le 2 (Nat.pow 2 (Nat.sub w i)) := @Nat.pow_le_pow_right 2 rfl _ _ (show Nat.le 1 (Nat.sub w i) by omega)
    have heven : Nat.mod (Nat.pow 2 (Nat.sub w i)) 2 = 0 := by
      have he : Nat.pow 2 (Nat.sub w i) = Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.sub w i) 1)) := by
        rw [← Nat.pow_succ']; congr 1; omega
      omega
    have hodd : Nat.mod (Nat.sub (Nat.pow 2 (Nat.sub w i)) 1) 2 = 1 := by omega
    simp only [decide_eq_true_eq]; try exact hodd
  · simp only [h, decide_false]
    have hle : Nat.le w i := Nat.le_of_not_lt h
    have hp : Nat.le (Nat.pow 2 w) (Nat.pow 2 i) := @Nat.pow_le_pow_right 2 rfl _ _ hle
    have h1 : Nat.le 1 (Nat.pow 2 w) := Nat.two_pow_pos w
    exact Nat.testBit_lt_two_pow (by omega)

theorem Nat.div_two_lt_of_pos {n : Nat} (h : Nat.lt 0 n) : Nat.lt (Nat.div n 2) n := by omega

theorem Nat.bitwiseAux_zero_zero (f : Bool → Bool → Bool) (fuel : Nat) :
    Nat.bitwiseAux f fuel 0 0 = 0 := by
  cases fuel with
  | zero => rfl
  | succ k =>
    dsimp only [Nat.bitwiseAux]
    cases f false true with
    | false => rfl
    | true => rfl

theorem Nat.bitwiseAux_succ_succ (f : Bool → Bool → Bool) (fl a' b' : Nat) :
    Nat.bitwiseAux f (Nat.succ fl) (Nat.succ a') (Nat.succ b') =
    Nat.add (match f (Nat.beq (Nat.mod (Nat.succ a') 2) 1) (Nat.beq (Nat.mod (Nat.succ b') 2) 1) with | false => 0 | true => 1)
      (Nat.mul 2 (Nat.bitwiseAux f fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2))) := rfl

theorem Nat.bitwiseAux_lt_two_pow (f : Bool → Bool → Bool) (hf : f false false = false) (w fuel a b : Nat)
    (ha : Nat.lt a (Nat.pow 2 w)) (hb : Nat.lt b (Nat.pow 2 w)) :
    Nat.lt (Nat.bitwiseAux f fuel a b) (Nat.pow 2 w) := by
  revert hb; revert ha; revert b; revert a; revert fuel
  induction w with
  | zero =>
    intro fuel a b ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    rw [ha0, hb0, Nat.bitwiseAux_zero_zero f fuel]
    try rfl
  | succ k ih =>
    intro fuel a b ha hb
    cases fuel with
    | zero => exact Nat.two_pow_pos (Nat.succ k)
    | succ fl =>
      revert hb; revert ha
      cases a with
      | zero =>
        intro ha hb
        dsimp only [Nat.bitwiseAux]
        cases f false true with
        | false => exact Nat.two_pow_pos (Nat.succ k)
        | true => exact hb
      | succ a' =>
        intro ha
        cases b with
        | zero =>
          intro hb
          dsimp only [Nat.bitwiseAux]
          cases f true false with
          | false => exact Nat.two_pow_pos (Nat.succ k)
          | true => exact ha
        | succ b' =>
          intro hb
          rw [Nat.bitwiseAux_succ_succ]
          have hpw : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
          have ha2 : Nat.lt (Nat.div (Nat.succ a') 2) (Nat.pow 2 k) := by omega
          have hb2 : Nat.lt (Nat.div (Nat.succ b') 2) (Nat.pow 2 k) := by omega
          have hrec : Nat.lt (Nat.bitwiseAux f fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)) (Nat.pow 2 k) := ih fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2) ha2 hb2
          cases f (Nat.beq (Nat.mod (Nat.succ a') 2) 1) (Nat.beq (Nat.mod (Nat.succ b') 2) 1) with
          | false => dsimp only []; omega
          | true => dsimp only []; omega

theorem Nat.bitwiseAux_and_lt_two_pow (w fuel a b : Nat) (hb : Nat.lt b (Nat.pow 2 w)) :
    Nat.lt (Nat.bitwiseAux Bool.and fuel a b) (Nat.pow 2 w) := by
  revert hb; revert b; revert a; revert fuel
  induction w with
  | zero =>
    intro fuel a b hb
    have hb0 : b = 0 := by omega
    rw [hb0]
    cases fuel with
    | zero => rfl
    | succ fl =>
      cases a with
      | zero => rfl
      | succ a' => rfl
  | succ k ih =>
    intro fuel a b hb
    cases fuel with
    | zero => exact Nat.two_pow_pos (Nat.succ k)
    | succ fl =>
      revert hb
      cases a with
      | zero => intro hb; exact Nat.two_pow_pos (Nat.succ k)
      | succ a' =>
        cases b with
        | zero => intro hb; exact Nat.two_pow_pos (Nat.succ k)
        | succ b' =>
          intro hb
          rw [Nat.bitwiseAux_succ_succ]
          have hpw : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
          have hb2 : Nat.lt (Nat.div (Nat.succ b') 2) (Nat.pow 2 k) := by omega
          have hrec : Nat.lt (Nat.bitwiseAux Bool.and fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)) (Nat.pow 2 k) := ih fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2) hb2
          cases Bool.and (Nat.beq (Nat.mod (Nat.succ a') 2) 1) (Nat.beq (Nat.mod (Nat.succ b') 2) 1) with
          | false => dsimp only []; omega
          | true => dsimp only []; omega

theorem Nat.bitwise_eq_aux (f : Bool → Bool → Bool) (a b : Nat) :
    Nat.bitwise f a b = Nat.bitwiseAux f (Nat.add a b) a b := by
  cases a with
  | zero =>
    cases b with
    | zero =>
      dsimp only [Nat.bitwise, Nat.bitwiseAux]
      cases f false true with
      | false => rfl
      | true => rfl
    | succ b' => rw [Nat.zero_add]; rfl
  | succ a' =>
    cases b with
    | zero => rfl
    | succ b' => rfl

theorem Nat.and_lt_two_pow {n : Nat} (x : Nat) {y : Nat} (hy : Nat.lt y (Nat.pow 2 n)) : Nat.lt (Nat.land x y) (Nat.pow 2 n) := by
  dsimp only [Nat.land]
  rw [Nat.bitwise_eq_aux]
  exact Nat.bitwiseAux_and_lt_two_pow n (Nat.add x y) x y hy

theorem Nat.or_lt_two_pow {n x y : Nat} (hx : Nat.lt x (Nat.pow 2 n)) (hy : Nat.lt y (Nat.pow 2 n)) : Nat.lt (Nat.lor x y) (Nat.pow 2 n) := by
  dsimp only [Nat.lor]
  rw [Nat.bitwise_eq_aux]
  exact Nat.bitwiseAux_lt_two_pow Bool.or rfl n (Nat.add x y) x y hx hy

theorem Nat.testBit_zero_eq_beq (n : Nat) : Nat.testBit n 0 = Nat.beq (Nat.mod n 2) 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : Nat.div n 1 = n := by omega
  rw [h1]
  have hm : Nat.lt (Nat.mod n 2) 2 := Nat.mod_lt n (by omega)
  revert hm
  cases Nat.mod n 2 with
  | zero => intro _; rfl
  | succ k => cases k with | zero => intro _; rfl | succ k2 => intro hm; exfalso; omega

theorem Nat.testBit_bool_cond_left (f : Bool → Bool → Bool) (hf : f false false = false) (b i : Nat) :
    Nat.testBit (match f false true with | false => 0 | true => b) i = f false (Nat.testBit b i) := by
  have h : ∀ (ft tb : Bool), f false true = ft → Nat.testBit b i = tb →
      Nat.testBit (match ft with | false => 0 | true => b) i = f false tb := by
    intro ft tb hft htb
    cases ft with
    | false =>
      dsimp only []
      rw [Nat.testBit_zero]
      cases tb with
      | false => exact Eq.symm hf
      | true => exact Eq.symm hft
    | true =>
      dsimp only []
      rw [htb]
      cases tb with
      | false => exact Eq.symm hf
      | true => exact Eq.symm hft
  exact h (f false true) (Nat.testBit b i) rfl rfl

theorem Nat.testBit_bool_cond_right (f : Bool → Bool → Bool) (hf : f false false = false) (a i : Nat) :
    Nat.testBit (match f true false with | false => 0 | true => a) i = f (Nat.testBit a i) false := by
  have h : ∀ (tf ta : Bool), f true false = tf → Nat.testBit a i = ta →
      Nat.testBit (match tf with | false => 0 | true => a) i = f ta false := by
    intro tf ta htf hta
    cases tf with
    | false =>
      dsimp only []
      rw [Nat.testBit_zero]
      cases ta with
      | false => exact Eq.symm hf
      | true => exact Eq.symm htf
    | true =>
      dsimp only []
      rw [hta]
      cases ta with
      | false => exact Eq.symm hf
      | true => exact Eq.symm htf
  exact h (f true false) (Nat.testBit a i) rfl rfl

theorem Nat.testBit_bitwiseAux (f : Bool → Bool → Bool) (hf : f false false = false) (i fuel a b : Nat)
    (hfl : Nat.le (Nat.add a b) fuel) :
    Nat.testBit (Nat.bitwiseAux f fuel a b) i = f (Nat.testBit a i) (Nat.testBit b i) := by
  revert hfl; revert b; revert a; revert fuel
  induction i with
  | zero =>
    intro fuel
    cases fuel with
    | zero =>
      intro a b hfl
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      dsimp only [Nat.bitwiseAux]
      simp only [ha0, hb0, Nat.testBit_zero, hf]
    | succ fl =>
      intro a b hfl
      revert hfl
      cases a with
      | zero =>
        intro hfl
        dsimp only [Nat.bitwiseAux]
        rw [Nat.testBit_zero]
        exact Nat.testBit_bool_cond_left f hf b 0
      | succ a' =>
        cases b with
        | zero =>
          intro hfl
          dsimp only [Nat.bitwiseAux]
          rw [Nat.testBit_zero]
          exact Nat.testBit_bool_cond_right f hf (Nat.succ a') 0
        | succ b' =>
          intro hfl
          rw [Nat.bitwiseAux_succ_succ]
          rw [Nat.testBit_zero_eq_beq, Nat.testBit_zero_eq_beq (Nat.succ a'), Nat.testBit_zero_eq_beq (Nat.succ b')]
          rw [Nat.add_mul_mod_self_left]
          cases f (Nat.beq (Nat.mod (Nat.succ a') 2) 1) (Nat.beq (Nat.mod (Nat.succ b') 2) 1) with
          | false => rfl
          | true => rfl
  | succ k ih =>
    intro fuel
    cases fuel with
    | zero =>
      intro a b hfl
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      dsimp only [Nat.bitwiseAux]
      simp only [ha0, hb0, Nat.testBit_zero, hf]
    | succ fl =>
      intro a b hfl
      revert hfl
      cases a with
      | zero =>
        intro hfl
        dsimp only [Nat.bitwiseAux]
        rw [Nat.testBit_zero]
        exact Nat.testBit_bool_cond_left f hf b (Nat.succ k)
      | succ a' =>
        cases b with
        | zero =>
          intro hfl
          dsimp only [Nat.bitwiseAux]
          rw [Nat.testBit_zero]
          exact Nat.testBit_bool_cond_right f hf (Nat.succ a') (Nat.succ k)
        | succ b' =>
          intro hfl
          rw [Nat.bitwiseAux_succ_succ]
          rw [Nat.testBit_succ, Nat.testBit_succ (Nat.succ a'), Nat.testBit_succ (Nat.succ b')]
          have hfl2 : Nat.le (Nat.add (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)) fl := by omega
          have h2pos : Nat.lt 0 2 := rfl
          rw [Nat.add_mul_div_left _ _ h2pos]
          cases f (Nat.beq (Nat.mod (Nat.succ a') 2) 1) (Nat.beq (Nat.mod (Nat.succ b') 2) 1) with
          | false =>
            change Nat.testBit (Nat.add 0 (Nat.bitwiseAux f fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2))) k = f (Nat.testBit (Nat.div (Nat.succ a') 2) k) (Nat.testBit (Nat.div (Nat.succ b') 2) k)
            rw [Nat.zero_add]; exact ih fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2) hfl2
          | true =>
            change Nat.testBit (Nat.add 0 (Nat.bitwiseAux f fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2))) k = f (Nat.testBit (Nat.div (Nat.succ a') 2) k) (Nat.testBit (Nat.div (Nat.succ b') 2) k)
            rw [Nat.zero_add]; exact ih fl (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2) hfl2

theorem Nat.testBit_land (a b i : Nat) : Nat.testBit (Nat.land a b) i = Bool.and (Nat.testBit a i) (Nat.testBit b i) := by
  dsimp only [Nat.land]
  rw [Nat.bitwise_eq_aux]
  exact Nat.testBit_bitwiseAux Bool.and rfl i (Nat.add a b) a b (Nat.le_refl _)

theorem Nat.testBit_lor (a b i : Nat) : Nat.testBit (Nat.lor a b) i = Bool.or (Nat.testBit a i) (Nat.testBit b i) := by
  dsimp only [Nat.lor]
  rw [Nat.bitwise_eq_aux]
  exact Nat.testBit_bitwiseAux Bool.or rfl i (Nat.add a b) a b (Nat.le_refl _)

theorem Nat.testBit_xor (a b i : Nat) : Nat.testBit (Nat.xor a b) i = Bool.xor (Nat.testBit a i) (Nat.testBit b i) := by
  dsimp only [Nat.xor]
  rw [Nat.bitwise_eq_aux]
  exact Nat.testBit_bitwiseAux Bool.xor rfl i (Nat.add a b) a b (Nat.le_refl _)

theorem Nat.bitwiseAux_and_le_right (fl a b : Nat) : Nat.le (Nat.bitwiseAux Bool.and fl a b) b := by
  revert b; revert a
  induction fl with
  | zero => intro a b; exact Nat.zero_le b
  | succ k ih =>
    intro a b
    cases a with
    | zero => exact Nat.zero_le b
    | succ a' =>
      cases b with
      | zero => exact Nat.zero_le 0
      | succ b' =>
        rw [Nat.bitwiseAux_succ_succ]
        have hrec := ih (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)
        cases hb_mod : Nat.beq (Nat.mod (Nat.succ b') 2) 1 with
        | false =>
          cases Nat.beq (Nat.mod (Nat.succ a') 2) 1 with
          | false =>
            change Nat.le (Nat.add 0 (Nat.mul 2 (Nat.bitwiseAux Bool.and k (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)))) (Nat.succ b')
            omega
          | true =>
            change Nat.le (Nat.add 0 (Nat.mul 2 (Nat.bitwiseAux Bool.and k (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)))) (Nat.succ b')
            omega
        | true =>
          have hb1 : Nat.mod (Nat.succ b') 2 = 1 := Nat.eq_of_beq _ _ hb_mod
          cases Nat.beq (Nat.mod (Nat.succ a') 2) 1 with
          | false =>
            change Nat.le (Nat.add 0 (Nat.mul 2 (Nat.bitwiseAux Bool.and k (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)))) (Nat.succ b')
            omega
          | true =>
            change Nat.le (Nat.add 1 (Nat.mul 2 (Nat.bitwiseAux Bool.and k (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)))) (Nat.succ b')
            omega

theorem Nat.and_le_right {n m : Nat} : Nat.le (Nat.land n m) m := by
  dsimp only [Nat.land]
  rw [Nat.bitwise_eq_aux]
  exact Nat.bitwiseAux_and_le_right (Nat.add n m) n m

theorem Nat.bitwiseAux_and_le_left (fl a b : Nat) : Nat.le (Nat.bitwiseAux Bool.and fl a b) a := by
  revert b; revert a
  induction fl with
  | zero => intro a b; exact Nat.zero_le a
  | succ k ih =>
    intro a b
    cases a with
    | zero => exact Nat.zero_le 0
    | succ a' =>
      cases b with
      | zero => exact Nat.zero_le (Nat.succ a')
      | succ b' =>
        rw [Nat.bitwiseAux_succ_succ]
        have hrec := ih (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)
        cases ha_mod : Nat.beq (Nat.mod (Nat.succ a') 2) 1 with
        | false =>
          change Nat.le (Nat.add 0 (Nat.mul 2 (Nat.bitwiseAux Bool.and k (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)))) (Nat.succ a')
          omega
        | true =>
          have ha1 : Nat.mod (Nat.succ a') 2 = 1 := Nat.eq_of_beq _ _ ha_mod
          cases Nat.beq (Nat.mod (Nat.succ b') 2) 1 with
          | false =>
            change Nat.le (Nat.add 0 (Nat.mul 2 (Nat.bitwiseAux Bool.and k (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)))) (Nat.succ a')
            omega
          | true =>
            change Nat.le (Nat.add 1 (Nat.mul 2 (Nat.bitwiseAux Bool.and k (Nat.div (Nat.succ a') 2) (Nat.div (Nat.succ b') 2)))) (Nat.succ a')
            omega

theorem Nat.and_le_left {n m : Nat} : Nat.le (Nat.land n m) n := by
  dsimp only [Nat.land]
  rw [Nat.bitwise_eq_aux]
  exact Nat.bitwiseAux_and_le_left (Nat.add n m) n m

theorem Nat.eq_of_testBit_eq_lt (w a b : Nat) (ha : Nat.lt a (Nat.pow 2 w)) (hb : Nat.lt b (Nat.pow 2 w))
    (h : ∀ (i : Nat), Nat.lt i w → Nat.testBit a i = Nat.testBit b i) : a = b := by
  revert h; revert hb; revert ha; revert b; revert a
  induction w with
  | zero => intro a b ha hb _; omega
  | succ k ih =>
    intro a b ha hb h
    have hpw : Nat.pow 2 (Nat.succ k) = Nat.mul 2 (Nat.pow 2 k) := Nat.pow_succ' 2 k
    have ha2 : Nat.lt (Nat.div a 2) (Nat.pow 2 k) := by omega
    have hb2 : Nat.lt (Nat.div b 2) (Nat.pow 2 k) := by omega
    have hdiv : Nat.div a 2 = Nat.div b 2 := by
      apply ih (Nat.div a 2) (Nat.div b 2) ha2 hb2
      intro i hi
      rw [← Nat.testBit_succ, ← Nat.testBit_succ]
      exact h (Nat.succ i) (Nat.succ_le_succ hi)
    have h0 : Nat.testBit a 0 = Nat.testBit b 0 := h 0 (by omega)
    rw [Nat.testBit_zero_eq_beq, Nat.testBit_zero_eq_beq] at h0
    have hmod : Nat.mod a 2 = Nat.mod b 2 := by
      have hma : Nat.lt (Nat.mod a 2) 2 := Nat.mod_lt a (by omega)
      have hmb : Nat.lt (Nat.mod b 2) 2 := Nat.mod_lt b (by omega)
      revert h0; revert hmb; revert hma
      cases Nat.mod a 2 with
      | zero =>
        cases Nat.mod b 2 with
        | zero => intro _ _ _; rfl
        | succ kb => cases kb with | zero => intro _ _ h0; exfalso; exact Bool.false_ne_true h0 | succ kb2 => intro _ hmb _; exfalso; omega
      | succ ka =>
        cases ka with
        | zero =>
          cases Nat.mod b 2 with
          | zero => intro _ _ h0; exfalso; exact Bool.true_ne_false h0
          | succ kb => cases kb with | zero => intro _ _ _; rfl | succ kb2 => intro _ hmb _; exfalso; omega
        | succ ka2 => intro hma _ _; exfalso; omega
    omega

theorem Int.toNat_natCast (n : Nat) : Int.toNat (Int.ofNat n) = n := rfl

theorem Int.natCast_pos {n : Nat} : Iff (Int.lt (Int.ofNat 0) (Int.ofNat n)) (Nat.lt 0 n) := by
  constructor
  · intro h; exact h
  · intro h; exact h

theorem Int.shiftRight_eq_div_pow (a : Int) (n : Nat) : Int.shiftRight a n = Int.div a (Int.ofNat (Nat.pow 2 n)) := rfl

theorem Int.ediv_lt_of_lt_mul {a b c : Int} (hb : Int.lt (Int.ofNat 0) b) (h : Int.lt a (Int.mul c b)) : Int.lt (Int.div a b) c := by
  revert h; revert hb
  cases b with
  | ofNat bn =>
    intro hb h
    apply Int.lt_of_not_le
    intro hge
    have hm : Int.le (Int.mul (Int.ofNat bn) c) (Int.mul (Int.ofNat bn) (Int.div a (Int.ofNat bn))) := Int.mul_le_mul_ofNat_left bn hge
    have heq : Int.add (Int.mul (Int.ofNat bn) (Int.div a (Int.ofNat bn))) (Int.mod a (Int.ofNat bn)) = a := Int.ediv_add_emod a (Int.ofNat bn)
    have hr : Int.le (Int.ofNat 0) (Int.mod a (Int.ofNat bn)) := Int.emod_nonneg_nat a hb
    rw [Int.mul_comm c (Int.ofNat bn)] at h
    omega
  | negSucc bn => intro hb _; exfalso; exact Bool.false_ne_true hb

theorem Int.ofNat_mul (a b : Nat) : Int.ofNat (Nat.mul a b) = Int.mul (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.ofNat_add (a b : Nat) : Int.ofNat (Nat.add a b) = Int.add (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.le_ediv_of_mul_le {a b c : Int} (hb : Int.lt (Int.ofNat 0) b) (h : Int.le (Int.mul c b) a) : Int.le c (Int.div a b) := by
  revert h; revert hb
  cases b with
  | ofNat bn =>
    intro hb h
    rw [Int.mul_comm c (Int.ofNat bn)] at h
    exact Int.le_ediv_of_mul_le_nat hb h
  | negSucc bn => intro hb _; exfalso; exact Bool.false_ne_true hb

def Nat.gcdFuel (fuel a b : Nat) : Nat :=
  match fuel with
  | 0 => a
  | Nat.succ k =>
    match b with
    | 0 => a
    | Nat.succ b' => Nat.gcdFuel k (Nat.succ b') (Nat.mod a (Nat.succ b'))

def Nat.gcd (a b : Nat) : Nat := Nat.gcdFuel b a b

def Nat.Coprime (a b : Nat) : Prop := Nat.gcd a b = 1

theorem Nat.gcdFuel_dvd_both (fuel a b : Nat) (hfb : Nat.le b fuel) :
    Nat.dvd (Nat.gcdFuel fuel a b) a ∧ Nat.dvd (Nat.gcdFuel fuel a b) b := by
  revert hfb; revert b; revert a
  induction fuel with
  | zero =>
    intro a b hfb
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact ⟨Nat.dvd_refl a, ⟨0, rfl⟩⟩
  | succ k ih =>
    intro a b hfb
    cases b with
    | zero => exact ⟨Nat.dvd_refl a, ⟨0, rfl⟩⟩
    | succ b' =>
      dsimp only [Nat.gcdFuel]
      have hpos : Nat.lt 0 (Nat.succ b') := rfl
      have hlt : Nat.lt (Nat.mod a (Nat.succ b')) (Nat.succ b') := Nat.mod_lt a hpos
      have hfk : Nat.le (Nat.mod a (Nat.succ b')) k := by omega
      have hrec := ih (Nat.succ b') (Nat.mod a (Nat.succ b')) hfk
      have hd1 : Nat.dvd (Nat.gcdFuel k (Nat.succ b') (Nat.mod a (Nat.succ b'))) (Nat.mul (Nat.succ b') (Nat.div a (Nat.succ b'))) :=
        Nat.dvd_trans hrec.1 (Nat.dvd_mul_right (Nat.succ b') (Nat.div a (Nat.succ b')))
      have hdsum : Nat.dvd (Nat.gcdFuel k (Nat.succ b') (Nat.mod a (Nat.succ b'))) (Nat.add (Nat.mul (Nat.succ b') (Nat.div a (Nat.succ b'))) (Nat.mod a (Nat.succ b'))) :=
        Nat.dvd_add hd1 hrec.2
      rw [Nat.div_add_mod] at hdsum
      exact ⟨hdsum, hrec.1⟩

theorem Nat.gcd_dvd_left (a b : Nat) : Nat.dvd (Nat.gcd a b) a :=
  (Nat.gcdFuel_dvd_both b a b (Nat.le_refl b)).1

theorem Nat.gcd_dvd_right (a b : Nat) : Nat.dvd (Nat.gcd a b) b :=
  (Nat.gcdFuel_dvd_both b a b (Nat.le_refl b)).2

theorem Nat.dvd_gcdFuel (fuel a b d : Nat) (hfb : Nat.le b fuel) (ha : Nat.dvd d a) (hb : Nat.dvd d b) :
    Nat.dvd d (Nat.gcdFuel fuel a b) := by
  revert hb; revert ha; revert hfb; revert b; revert a
  induction fuel with
  | zero =>
    intro a b _ ha _
    exact ha
  | succ k ih =>
    intro a b hfb ha hb
    cases b with
    | zero => exact ha
    | succ b' =>
      dsimp only [Nat.gcdFuel]
      have hpos : Nat.lt 0 (Nat.succ b') := rfl
      have hlt : Nat.lt (Nat.mod a (Nat.succ b')) (Nat.succ b') := Nat.mod_lt a hpos
      have hfk : Nat.le (Nat.mod a (Nat.succ b')) k := by omega
      have hrm : Nat.dvd d (Nat.mod a (Nat.succ b')) := by
        cases ha with
        | intro ka hka =>
          cases hb with
          | intro kb hkb =>
            refine ⟨Nat.sub ka (Nat.mul kb (Nat.div a (Nat.succ b'))), ?_⟩
            rw [Nat.mod_eq_sub, Nat.mul_sub, ← Nat.mul_assoc, ← hka, ← hkb]
      exact ih (Nat.succ b') (Nat.mod a (Nat.succ b')) hfk hb hrm

theorem Nat.dvd_gcd {d a b : Nat} (ha : Nat.dvd d a) (hb : Nat.dvd d b) : Nat.dvd d (Nat.gcd a b) :=
  Nat.dvd_gcdFuel b a b d (Nat.le_refl b) ha hb

theorem Nat.le_of_dvd {a b : Nat} (hb : Nat.lt 0 b) (hd : Nat.dvd a b) : Nat.le a b := by
  cases hd with
  | intro k hk =>
    cases k with
    | zero => rw [Nat.mul_zero] at hk; rw [hk] at hb; exfalso; exact Bool.false_ne_true hb
    | succ k' =>
      have hle : Nat.le (Nat.mul a 1) (Nat.mul a (Nat.succ k')) := Nat.mul_le_mul_left a (Nat.succ_le_succ (Nat.zero_le k'))
      rw [Nat.mul_one, ← hk] at hle
      exact hle

theorem Nat.pos_of_dvd_of_pos {a b : Nat} (hd : Nat.dvd a b) (hb : Nat.lt 0 b) : Nat.lt 0 a := by
  cases hd with
  | intro k hk =>
    cases a with
    | zero => rw [Nat.zero_mul] at hk; rw [hk] at hb; exfalso; exact Bool.false_ne_true hb
    | succ a' => exact Nat.succ_le_succ (Nat.zero_le a')

theorem Nat.gcd_le_left {a : Nat} (b : Nat) (h : Nat.lt 0 a) : Nat.le (Nat.gcd a b) a :=
  Nat.le_of_dvd h (Nat.gcd_dvd_left a b)

theorem Nat.gcd_le_right (a : Nat) {b : Nat} (h : Nat.lt 0 b) : Nat.le (Nat.gcd a b) b :=
  Nat.le_of_dvd h (Nat.gcd_dvd_right a b)

theorem Nat.gcd_pos_of_pos_left {a : Nat} (b : Nat) (h : Nat.lt 0 a) : Nat.lt 0 (Nat.gcd a b) :=
  Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a b) h

theorem Nat.gcd_pos_of_pos_right (a : Nat) {b : Nat} (h : Nat.lt 0 b) : Nat.lt 0 (Nat.gcd a b) :=
  Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a b) h

theorem Nat.gcd_comm (a b : Nat) : Nat.gcd a b = Nat.gcd b a := by
  have ha1 : Nat.dvd (Nat.gcd a b) a := Nat.gcd_dvd_left a b
  have hb1 : Nat.dvd (Nat.gcd a b) b := Nat.gcd_dvd_right a b
  have ha2 : Nat.dvd (Nat.gcd b a) b := Nat.gcd_dvd_left b a
  have hb2 : Nat.dvd (Nat.gcd b a) a := Nat.gcd_dvd_right b a
  have hd12 : Nat.dvd (Nat.gcd a b) (Nat.gcd b a) := Nat.dvd_gcd hb1 ha1
  have hd21 : Nat.dvd (Nat.gcd b a) (Nat.gcd a b) := Nat.dvd_gcd hb2 ha2
  cases hg : Nat.gcd a b with
  | zero =>
    rw [hg] at ha1 hb1
    cases ha1 with
    | intro k1 hk1 =>
      cases hb1 with
      | intro k2 hk2 =>
        rw [Nat.zero_mul] at hk1
        rw [Nat.zero_mul] at hk2
        rw [hk1, hk2]
        rfl
  | succ g' =>
    have hpos1 : Nat.lt 0 (Nat.gcd a b) := by
      rw [hg]
      rfl
    have hle1 : Nat.le (Nat.gcd b a) (Nat.gcd a b) := Nat.le_of_dvd hpos1 hd21
    have hpos2 : Nat.lt 0 (Nat.gcd b a) := Nat.pos_of_dvd_of_pos hd21 hpos1
    have hle2 : Nat.le (Nat.gcd a b) (Nat.gcd b a) := Nat.le_of_dvd hpos2 hd12
    rw [← hg]
    exact Nat.le_antisymm hle2 hle1

theorem Nat.gcdFuel_bezout (fuel a b : Nat) (hfb : Nat.le b fuel) :
    ∃ x : Int, ∃ y : Int, Int.add (Int.mul (Int.ofNat a) x) (Int.mul (Int.ofNat b) y) = Int.ofNat (Nat.gcdFuel fuel a b) := by
  revert hfb; revert b; revert a
  induction fuel with
  | zero =>
    intro a b hfb
    refine ⟨Int.ofNat 1, Int.ofNat 0, ?_⟩
    rw [Int.mul_one, Int.mul_zero, Int.add_zero]
  | succ k ih =>
    intro a b hfb
    cases b with
    | zero =>
      refine ⟨Int.ofNat 1, Int.ofNat 0, ?_⟩
      rw [Int.mul_one, Int.mul_zero, Int.add_zero]
    | succ b' =>
      dsimp only [Nat.gcdFuel]
      have hpos : Nat.lt 0 (Nat.succ b') := rfl
      have hlt : Nat.lt (Nat.mod a (Nat.succ b')) (Nat.succ b') := Nat.mod_lt a hpos
      have hfk : Nat.le (Nat.mod a (Nat.succ b')) k := by omega
      rcases ih (Nat.succ b') (Nat.mod a (Nat.succ b')) hfk with ⟨x, y, hxy⟩
      refine ⟨y, Int.sub x (Int.mul (Int.ofNat (Nat.div a (Nat.succ b'))) y), ?_⟩
      have hda : Int.ofNat a = Int.add (Int.mul (Int.ofNat (Nat.succ b')) (Int.ofNat (Nat.div a (Nat.succ b')))) (Int.ofNat (Nat.mod a (Nat.succ b'))) := by
        rw [← Int.ofNat_mul, ← Int.ofNat_add, Nat.div_add_mod]
      rw [hda, Int.add_mul, Int.mul_sub, Int.mul_assoc]
      rw [← Int.mul_assoc (Int.ofNat (Nat.succ b')) (Int.ofNat (Nat.div a (Nat.succ b'))) y]
      have hlin : Int.add (Int.add (Int.mul (Int.mul (Int.ofNat (Nat.succ b')) (Int.ofNat (Nat.div a (Nat.succ b')))) y) (Int.mul (Int.ofNat (Nat.mod a (Nat.succ b'))) y)) (Int.sub (Int.mul (Int.ofNat (Nat.succ b')) x) (Int.mul (Int.mul (Int.ofNat (Nat.succ b')) (Int.ofNat (Nat.div a (Nat.succ b')))) y)) = Int.add (Int.mul (Int.ofNat (Nat.succ b')) x) (Int.mul (Int.ofNat (Nat.mod a (Nat.succ b'))) y) := by omega
      rw [hlin]
      exact hxy

theorem Nat.Coprime.symm {a b : Nat} (h : Nat.Coprime a b) : Nat.Coprime b a := by
  dsimp only [Nat.Coprime]
  rw [Nat.gcd_comm]
  exact h

theorem Nat.dvd_of_int_mul_eq {a c : Nat} {z : Int} (h : Int.mul (Int.ofNat a) z = Int.ofNat c) : Nat.dvd a c := by
  cases z with
  | ofNat k =>
    refine ⟨k, ?_⟩
    rw [← Int.ofNat_mul] at h
    exact Eq.symm (TautLin.ofNat_inj h)
  | negSucc k =>
    cases a with
    | zero =>
      rw [Int.mul_comm, Int.mul_zero] at h
      have hc0 : c = 0 := Eq.symm (TautLin.ofNat_inj h)
      exact ⟨0, hc0⟩
    | succ a' =>
      have hneg : Int.lt (Int.mul (Int.ofNat (Nat.succ a')) (Int.negSucc k)) (Int.ofNat 0) := by
        have hlt1 : Int.lt (Int.negSucc k) (Int.ofNat 0) := by omega
        have hle1 : Int.lt (Int.mul (Int.ofNat (Nat.succ a')) (Int.negSucc k)) (Int.mul (Int.ofNat (Nat.succ a')) (Int.ofNat 0)) :=
          Int.mul_lt_mul_ofNat_left (Nat.succ_le_succ (Nat.zero_le a')) hlt1
        rw [Int.mul_zero] at hle1
        exact hle1
      omega

theorem Nat.Coprime.dvd_of_dvd_mul_right {a b c : Nat} (hcop : Nat.Coprime a b) (hd : Nat.dvd a (Nat.mul c b)) : Nat.dvd a c := by
  rcases Nat.gcdFuel_bezout b a b (Nat.le_refl b) with ⟨x, y, hxy⟩
  have h1 : Int.add (Int.mul (Int.ofNat a) x) (Int.mul (Int.ofNat b) y) = Int.ofNat 1 := by
    rw [hxy]; exact congrArg Int.ofNat hcop
  cases hd with
  | intro k hk =>
    have hmul : Int.mul (Int.ofNat c) (Int.add (Int.mul (Int.ofNat a) x) (Int.mul (Int.ofNat b) y)) = Int.ofNat c := by
      rw [h1, Int.mul_one]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (Int.ofNat c) (Int.ofNat a), Int.mul_assoc] at hmul
    rw [← Int.mul_assoc (Int.ofNat c) (Int.ofNat b) y, ← Int.ofNat_mul c b, hk, Int.ofNat_mul, Int.mul_assoc] at hmul
    rw [← Int.mul_add] at hmul
    exact Nat.dvd_of_int_mul_eq hmul

theorem Nat.Coprime.dvd_of_dvd_mul_left {a b c : Nat} (hcop : Nat.Coprime a b) (hd : Nat.dvd a (Nat.mul b c)) : Nat.dvd a c := by
  rw [Nat.mul_comm] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_right hcop hd

theorem Nat.Coprime.mul_left {a b c : Nat} (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) : Nat.Coprime (Nat.mul a b) c := by
  dsimp only [Nat.Coprime]
  have hd1 : Nat.dvd (Nat.gcd (Nat.mul a b) c) (Nat.mul a b) := Nat.gcd_dvd_left (Nat.mul a b) c
  have hd2 : Nat.dvd (Nat.gcd (Nat.mul a b) c) c := Nat.gcd_dvd_right (Nat.mul a b) c
  have hcop_da : Nat.Coprime (Nat.gcd (Nat.mul a b) c) a := by
    dsimp only [Nat.Coprime]
    have h1 : Nat.dvd (Nat.gcd (Nat.gcd (Nat.mul a b) c) a) c := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd2
    have h2 : Nat.dvd (Nat.gcd (Nat.gcd (Nat.mul a b) c) a) a := Nat.gcd_dvd_right _ _
    have h3 : Nat.dvd (Nat.gcd (Nat.gcd (Nat.mul a b) c) a) (Nat.gcd a c) := Nat.dvd_gcd h2 h1
    rw [ha] at h3
    have hle := Nat.le_of_dvd (by omega : Nat.lt 0 1) h3
    have hpos := Nat.pos_of_dvd_of_pos h3 (by omega : Nat.lt 0 1)
    omega
  have hdb : Nat.dvd (Nat.gcd (Nat.mul a b) c) b := Nat.Coprime.dvd_of_dvd_mul_left hcop_da hd1
  have hdbc : Nat.dvd (Nat.gcd (Nat.mul a b) c) (Nat.gcd b c) := Nat.dvd_gcd hdb hd2
  rw [hb] at hdbc
  have hle := Nat.le_of_dvd (by omega : Nat.lt 0 1) hdbc
  have hpos := Nat.pos_of_dvd_of_pos hdbc (by omega : Nat.lt 0 1)
  omega

theorem Nat.Coprime.mul_right {a b c : Nat} (ha : Nat.Coprime a b) (hb : Nat.Coprime a c) : Nat.Coprime a (Nat.mul b c) :=
  Nat.Coprime.symm (Nat.Coprime.mul_left (Nat.Coprime.symm ha) (Nat.Coprime.symm hb))

theorem Nat.Coprime.pow_left (m : Nat) {a b : Nat} (h : Nat.Coprime a b) : Nat.Coprime (Nat.pow a m) b := by
  induction m with
  | zero =>
    dsimp only [Nat.Coprime, Nat.pow]
    have hle := Nat.gcd_le_left b (by omega : Nat.lt 0 1)
    have hpos := Nat.gcd_pos_of_pos_left b (by omega : Nat.lt 0 1)
    omega
  | succ k ih =>
    dsimp only [Nat.pow]
    exact Nat.Coprime.mul_left ih h

theorem Nat.Coprime.pow_right (m : Nat) {a b : Nat} (h : Nat.Coprime a b) : Nat.Coprime a (Nat.pow b m) :=
  Nat.Coprime.symm (Nat.Coprime.pow_left m (Nat.Coprime.symm h))

theorem Nat.testBit_or (a b i : Nat) : Nat.testBit (Nat.lor a b) i = Bool.or (Nat.testBit a i) (Nat.testBit b i) :=
  Nat.testBit_lor a b i

theorem Nat.eq_of_testBit_eq {a b : Nat} (h : ∀ i : Nat, Nat.testBit a i = Nat.testBit b i) : a = b := by
  have ha : Nat.lt a (Nat.pow 2 (Nat.add a b)) :=
    Nat.lt_of_lt_of_le (@Nat.lt_two_pow_self a) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ a + b))
  have hb : Nat.lt b (Nat.pow 2 (Nat.add a b)) :=
    Nat.lt_of_lt_of_le (@Nat.lt_two_pow_self b) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ a + b))
  exact Nat.eq_of_testBit_eq_lt (Nat.add a b) a b ha hb (fun i _ => h i)

theorem Nat.testBit_one (i : Nat) : Nat.testBit 1 i = decide (i = 0) := by
  cases i with
  | zero => decide
  | succ k =>
    have hlt : Nat.lt 1 (Nat.pow 2 (Nat.succ k)) := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ Nat.succ k)
      omega
    rw [Nat.testBit_lt_two_pow hlt]
    rfl

theorem Nat.div_one (n : Nat) : Nat.div n 1 = n := by omega

theorem Nat.and_assoc (a b c : Nat) : Nat.land (Nat.land a b) c = Nat.land a (Nat.land b c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_land, Nat.testBit_land, Nat.testBit_land]
  exact Bool.and_assoc (Nat.testBit a i) (Nat.testBit b i) (Nat.testBit c i)
