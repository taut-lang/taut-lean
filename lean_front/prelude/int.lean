-- lean_front/prelude/int.lean
-- 0-Axiom Kernel-Checked `Bool`, `Nat` Order/Div/Mod, and `Int` Parts/Order Theorems.
-- Embedded into `.rodata` via `@embed("prelude/")` and verified directly by `lean_kernel` (axioms = []).

-- Part 1: Bool & Nat Order / Division / Modulo Theorems
theorem Bool.eq_true_of_not_eq_false (b : Bool) (h : ¬ (b = false)) : b = true := by
  cases b with
  | false => exfalso; exact h rfl
  | true => rfl

theorem Bool.eq_false_of_not_eq_true (b : Bool) (h : ¬ (b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exfalso; exact h rfl

theorem Bool.eq_false_or_eq_true (b : Bool) : b = false ∨ b = true := by
  cases b with
  | false => left; rfl
  | true => right; rfl

theorem Bool.and_left {a b : Bool} (h : Bool.and a b = true) : a = true := by
  cases a with
  | false => exact h
  | true => rfl

theorem Bool.and_right {a b : Bool} (h : Bool.and a b = true) : b = true := by
  cases a with
  | false => exfalso; exact Bool.false_ne_true h
  | true => exact h

theorem Nat.ble_eq_false_of_lt {a b : Nat} (h : Nat.lt b a) : Nat.ble a b = false := by
  revert h; revert b
  induction a with
  | zero => intro b h; exfalso; exact Bool.false_ne_true h
  | succ a ih =>
    intro b
    cases b with
    | zero => intro _; rfl
    | succ b => intro h; exact @ih b h

theorem Nat.lt_of_ble_eq_false {a b : Nat} (h : Nat.ble a b = false) : Nat.lt b a := by
  revert h; revert b
  induction a with
  | zero => intro b h; exfalso; exact Bool.true_ne_false h
  | succ a ih =>
    intro b
    cases b with
    | zero => intro _; rfl
    | succ b => intro h; exact @ih b h

theorem Nat.le_or_gt (a b : Nat) : Nat.le a b ∨ Nat.lt b a := by
  have hc : Nat.ble a b = false ∨ Nat.ble a b = true := Bool.eq_false_or_eq_true (Nat.ble a b)
  cases hc with
  | inl hf => right; exact Nat.lt_of_ble_eq_false hf
  | inr ht => left; exact ht

theorem Nat.le_of_not_lt {a b : Nat} (h : ¬ (Nat.lt b a)) : Nat.le a b := by
  have hc : Nat.le a b ∨ Nat.lt b a := Nat.le_or_gt a b
  cases hc with
  | inl hle => exact hle
  | inr hlt => exfalso; exact h hlt

theorem Nat.not_le_of_gt {a b : Nat} (h : Nat.lt b a) : ¬ (Nat.le a b) := by
  intro hle
  have hf : Nat.ble a b = false := Nat.ble_eq_false_of_lt h
  exact Bool.false_ne_true (Eq.trans (Eq.symm hf) hle)

theorem Nat.not_lt_of_ge {n m : Nat} (h : Nat.le m n) : ¬ (Nat.lt n m) :=
  fun hlt => @Nat.not_le_of_gt m n hlt h

theorem Nat.not_lt {n m : Nat} : ¬ (Nat.lt n m) ↔ Nat.le m n :=
  Iff.intro (fun h => @Nat.le_of_not_lt m n h) (fun h => @Nat.not_lt_of_ge n m h)

theorem Nat.le_antisymm {a b : Nat} (h1 : Nat.le a b) (h2 : Nat.le b a) : a = b := by
  revert h2; revert h1; revert b
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => intro _ _; rfl
    | succ b => intro _ h2; exfalso; exact Bool.false_ne_true h2
  | succ a ih =>
    intro b
    cases b with
    | zero => intro h1 _; exfalso; exact Bool.false_ne_true h1
    | succ b => intro h1 h2; exact Nat.succ_congr a b (@ih b h1 h2)

theorem Nat.le_of_add_le_add_right {a b c : Nat} (h : Nat.le (Nat.add a c) (Nat.add b c)) : Nat.le a b := by
  revert h
  induction c with
  | zero => intro h; exact h
  | succ c ih => intro h; exact ih h

theorem Nat.add_right_cancel {a b c : Nat} (h : Nat.add a c = Nat.add b c) : a = b := by
  exact Nat.le_antisymm (Nat.le_of_add_le_add_right (Nat.le_of_eq h)) (Nat.le_of_add_le_add_right (Nat.le_of_eq (Eq.symm h)))

theorem Nat.sub_add_cancel {a b : Nat} (h : Nat.le b a) : Nat.add (Nat.sub a b) b = a := by
  rw [Nat.add_comm]; exact Nat.add_sub_of_le h

theorem Nat.add_sub_cancel (a b : Nat) : Nat.sub (Nat.add a b) b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.sub_succ_succ]; exact ih

theorem Nat.add_sub_cancel_left (a b : Nat) : Nat.sub (Nat.add a b) a = b := by
  rw [Nat.add_comm]; exact Nat.add_sub_cancel b a

theorem Nat.mul_zero (a : Nat) : Nat.mul a 0 = 0 := rfl

theorem Nat.add_mul (a b c : Nat) : Nat.mul (Nat.add a b) c = Nat.add (Nat.mul a c) (Nat.mul b c) := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem Nat.succ_pred_of_pos {n : Nat} (h : Nat.lt 0 n) : Nat.succ (Nat.pred n) = n := by
  revert h
  cases n with
  | zero => intro h; exfalso; exact Bool.false_ne_true h
  | succ k => intro _; rfl

theorem Nat.lt_of_lt_of_le {a b c : Nat} (h1 : Nat.lt a b) (h2 : Nat.le b c) : Nat.lt a c :=
  Nat.le_trans h1 h2

theorem Nat.one_le_two_pow {n : Nat} : Nat.le 1 (Nat.pow 2 n) :=
  Nat.two_pow_pos n

theorem Nat.sub_eq_zero_of_le {a b : Nat} (h : Nat.le a b) : Nat.sub a b = 0 := by
  revert h; revert b
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => intro _; rfl
    | succ b ih2 => intro _; exact Nat.congr Nat.pred (ih2 (Nat.zero_le b))
  | succ a ih =>
    intro b
    cases b with
    | zero => intro h; exfalso; exact Bool.false_ne_true h
    | succ b => intro h; rw [Nat.sub_succ_succ]; exact @ih b h

theorem Nat.sub_le_of_le_add {a b c : Nat} (h : Nat.le a (Nat.add b c)) : Nat.le (Nat.sub a c) b := by
  have hc : Nat.le c a ∨ Nat.lt a c := Nat.le_or_gt c a
  cases hc with
  | inl hca =>
    apply Nat.le_of_add_le_add_right
    rw [Nat.sub_add_cancel hca]
    exact h
  | inr hac =>
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hac)]

theorem Nat.divFuel_mul_le (fuel a b : Nat) : Nat.le (Nat.mul b (Nat.divFuel fuel a b)) a := by
  revert a
  induction fuel with
  | zero => intro a; exact Nat.zero_le a
  | succ f ih =>
    intro a
    have hcond : Bool.and (Nat.ble 1 b) (Nat.ble b a) = false ∨ Bool.and (Nat.ble 1 b) (Nat.ble b a) = true :=
      Bool.eq_false_or_eq_true (Bool.and (Nat.ble 1 b) (Nat.ble b a))
    dsimp only [Nat.divFuel]
    cases hcond with
    | inl hf => rw [hf]
    | inr ht =>
      rw [ht]
      have hba : Nat.le b a := Bool.and_right ht
      have hsub : Nat.le (Nat.mul b (Nat.divFuel f (Nat.sub a b) b)) (Nat.sub a b) := ih (Nat.sub a b)
      have hstep : Nat.le (Nat.add (Nat.mul b (Nat.divFuel f (Nat.sub a b) b)) b) (Nat.add (Nat.sub a b) b) :=
        Nat.add_le_add_right hsub b
      rw [Nat.sub_add_cancel hba] at hstep
      exact hstep

theorem Nat.div_mul_le (a b : Nat) : Nat.le (Nat.mul b (Nat.div a b)) a :=
  Nat.divFuel_mul_le a a b

theorem Nat.divFuel_lt_mul (fuel a b : Nat) (hfa : Nat.le a fuel) (hb : Nat.lt 0 b) :
    Nat.lt a (Nat.mul b (Nat.succ (Nat.divFuel fuel a b))) := by
  revert hfa; revert a
  induction fuel with
  | zero =>
    intro a hfa
    have h1 : Nat.le (Nat.succ a) 1 := Nat.succ_le_succ hfa
    have h2 : Nat.le (Nat.succ a) b := Nat.le_trans h1 hb
    rw [Nat.mul_one]
    exact h2
  | succ f ih =>
    intro a hfa
    have hcond : Bool.and (Nat.ble 1 b) (Nat.ble b a) = false ∨ Bool.and (Nat.ble 1 b) (Nat.ble b a) = true :=
      Bool.eq_false_or_eq_true (Bool.and (Nat.ble 1 b) (Nat.ble b a))
    dsimp only [Nat.divFuel]
    cases hcond with
    | inl hf =>
      rw [hf]
      have hb1 : Nat.ble 1 b = true := hb
      rw [hb1] at hf
      have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf
      rw [Nat.mul_one]
      exact hab
    | inr ht =>
      rw [ht]
      have hba : Nat.le b a := Bool.and_right ht
      have hle : Nat.le a (Nat.add f b) := Nat.le_trans hfa (Nat.add_le_add_left hb f)
      have hsub_le : Nat.le (Nat.sub a b) f := Nat.sub_le_of_le_add hle
      have hih : Nat.lt (Nat.sub a b) (Nat.mul b (Nat.succ (Nat.divFuel f (Nat.sub a b) b))) := ih (Nat.sub a b) hsub_le
      have hstep : Nat.le (Nat.add (Nat.succ (Nat.sub a b)) b) (Nat.add (Nat.mul b (Nat.succ (Nat.divFuel f (Nat.sub a b) b))) b) :=
        Nat.add_le_add_right hih b
      rw [Nat.succ_add (Nat.sub a b) b, Nat.sub_add_cancel hba] at hstep
      exact hstep

theorem Nat.lt_mul_div_succ (a b : Nat) (hb : Nat.lt 0 b) : Nat.lt a (Nat.mul b (Nat.succ (Nat.div a b))) :=
  Nat.divFuel_lt_mul a a b (Nat.le_refl a) hb

theorem Nat.div_le_of_le_mul {a b c : Nat} (hb : Nat.lt 0 b) (h : Nat.le a (Nat.mul b c)) : Nat.le (Nat.div a b) c := by
  apply Nat.le_of_not_lt
  intro hlt
  have hm1 : Nat.le (Nat.mul b (Nat.succ c)) (Nat.mul b (Nat.div a b)) := Nat.mul_le_mul_left b hlt
  have hm2 : Nat.le (Nat.mul b (Nat.succ c)) (Nat.mul b c) := Nat.le_trans hm1 (Nat.le_trans (Nat.div_mul_le a b) h)
  have hm3 : Nat.lt (Nat.mul b c) (Nat.mul b (Nat.succ c)) := Nat.add_le_add_left hb (Nat.mul b c)
  exact Nat.not_le_of_gt hm3 hm2

theorem Nat.le_div_of_mul_le {a b c : Nat} (hb : Nat.lt 0 b) (h : Nat.le (Nat.mul b c) a) : Nat.le c (Nat.div a b) := by
  apply Nat.le_of_not_lt
  intro hlt
  have hm1 : Nat.le (Nat.mul b (Nat.succ (Nat.div a b))) (Nat.mul b c) := Nat.mul_le_mul_left b hlt
  have hm2 : Nat.lt a (Nat.mul b c) := Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ a b hb) hm1
  exact Nat.not_le_of_gt hm2 h

theorem Nat.div_lt_of_lt_mul {a b c : Nat} (hb : Nat.lt 0 b) (h : Nat.lt a (Nat.mul b c)) : Nat.lt (Nat.div a b) c := by
  apply Nat.le_of_not_lt
  intro hlt
  have hm1 : Nat.le (Nat.mul b c) (Nat.mul b (Nat.div a b)) := Nat.mul_le_mul_left b hlt
  have hm2 : Nat.le (Nat.mul b c) a := Nat.le_trans hm1 (Nat.div_mul_le a b)
  exact Nat.not_le_of_gt h hm2

theorem Nat.div_add_mod (a b : Nat) : Nat.add (Nat.mul b (Nat.div a b)) (Nat.mod a b) = a :=
  Nat.add_sub_of_le (Nat.div_mul_le a b)

theorem Nat.mod_lt (a : Nat) {b : Nat} (hb : Nat.lt 0 b) : Nat.lt (Nat.mod a b) b := by
  apply @Nat.le_of_add_le_add_right (Nat.succ (Nat.mod a b)) b (Nat.mul b (Nat.div a b))
  rw [Nat.succ_add, Nat.add_comm (Nat.mod a b), Nat.div_add_mod]
  rw [Nat.add_comm b]
  exact Nat.lt_mul_div_succ a b hb

-- Part 2: Int Positive/Negative Parts & `subNatNat` Equivalence / Order
def Int.posPart (x : Int) : Nat := @Int.rec (fun _ => Nat) (fun n => n) (fun _ => 0) x

def Int.negPart (x : Int) : Nat := @Int.rec (fun _ => Nat) (fun _ => 0) (fun n => Nat.succ n) x

theorem Int.subNatNat_pos_neg (x : Int) : Int.subNatNat (Int.posPart x) (Int.negPart x) = x := by
  cases x with | ofNat n => rfl | negSucc n => rfl

theorem Int.subNatNat_eq_of_add_eq (a b c d : Nat) (h : Nat.add a d = Nat.add c b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  have h1 : Nat.ble b a = false ∨ Nat.ble b a = true := Bool.eq_false_or_eq_true (Nat.ble b a)
  have h2 : Nat.ble d c = false ∨ Nat.ble d c = true := Bool.eq_false_or_eq_true (Nat.ble d c)
  dsimp only [Int.subNatNat]
  cases h1 with
  | inl hf1 =>
    rw [hf1]
    have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf1
    cases h2 with
    | inl hf2 =>
      rw [hf2]
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hsub : Nat.sub b a = Nat.sub d c := by
        apply @Nat.add_right_cancel (Nat.sub b a) (Nat.sub d c) (Nat.add a c)
        have hL : Nat.add (Nat.sub b a) (Nat.add a c) = Nat.add b c := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hab)]
        have hR : Nat.add (Nat.sub d c) (Nat.add a c) = Nat.add d a := by
          rw [Nat.add_comm a c, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hcd)]
        rw [hL, hR, Nat.add_comm b c, Nat.add_comm d a]
        exact Eq.symm h
      rw [hsub]
    | inr ht2 =>
      exfalso
      have hlt : Nat.lt (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add (Nat.succ a) d) (Nat.add b c) := Nat.add_le_add hab ht2
        rw [Nat.succ_add a d, Nat.add_comm b c] at s1
        exact s1
      exact Nat.not_le_of_gt hlt (Nat.le_of_eq (Eq.symm h))
  | inr ht1 =>
    rw [ht1]
    cases h2 with
    | inl hf2 =>
      exfalso
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hlt : Nat.lt (Nat.add c b) (Nat.add a d) := by
        have s1 : Nat.le (Nat.add (Nat.succ c) b) (Nat.add d a) := Nat.add_le_add hcd ht1
        rw [Nat.succ_add c b, Nat.add_comm d a] at s1
        exact s1
      exact Nat.not_le_of_gt hlt (Nat.le_of_eq h)
    | inr ht2 =>
      rw [ht2]
      have hsub : Nat.sub a b = Nat.sub c d := by
        apply @Nat.add_right_cancel (Nat.sub a b) (Nat.sub c d) (Nat.add b d)
        have hL : Nat.add (Nat.sub a b) (Nat.add b d) = Nat.add a d := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel ht1]
        have hR : Nat.add (Nat.sub c d) (Nat.add b d) = Nat.add c b := by
          rw [Nat.add_comm b d, ← Nat.add_assoc, Nat.sub_add_cancel ht2]
        rw [hL, hR]
        exact h
      rw [hsub]

theorem Int.subNatNat_le_of_nat_le (a b c d : Nat) (h : Nat.le (Nat.add a d) (Nat.add c b)) :
    Int.le (Int.subNatNat a b) (Int.subNatNat c d) := by
  have h1 : Nat.ble b a = false ∨ Nat.ble b a = true := Bool.eq_false_or_eq_true (Nat.ble b a)
  have h2 : Nat.ble d c = false ∨ Nat.ble d c = true := Bool.eq_false_or_eq_true (Nat.ble d c)
  dsimp only [Int.subNatNat]
  cases h1 with
  | inl hf1 =>
    rw [hf1]
    have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf1
    cases h2 with
    | inl hf2 =>
      rw [hf2]
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hp1 : Nat.lt 0 (Nat.sub b a) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub b a) a
        rw [Nat.sub_add_cancel (Nat.le_of_lt hab), Nat.add_comm 1 a]
        exact hab
      have hp2 : Nat.lt 0 (Nat.sub d c) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub d c) c
        rw [Nat.sub_add_cancel (Nat.le_of_lt hcd), Nat.add_comm 1 c]
        exact hcd
      have hsub : Nat.le (Nat.sub d c) (Nat.sub b a) := by
        apply @Nat.le_of_add_le_add_right (Nat.sub d c) (Nat.sub b a) (Nat.add c a)
        have hL : Nat.add (Nat.sub d c) (Nat.add c a) = Nat.add d a := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hcd)]
        have hR : Nat.add (Nat.sub b a) (Nat.add c a) = Nat.add b c := by
          rw [Nat.add_comm c a, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hab)]
        rw [hL, hR, Nat.add_comm d a, Nat.add_comm b c]
        exact h
      apply Nat.le_of_succ_le_succ
      rw [Nat.succ_pred_of_pos hp2, Nat.succ_pred_of_pos hp1]
      exact hsub
    | inr ht2 => rw [ht2]
  | inr ht1 =>
    rw [ht1]
    cases h2 with
    | inl hf2 =>
      exfalso
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hlt : Nat.lt (Nat.add c b) (Nat.add a d) := by
        have s1 : Nat.le (Nat.add (Nat.succ c) b) (Nat.add d a) := Nat.add_le_add hcd ht1
        rw [Nat.succ_add c b, Nat.add_comm d a] at s1
        exact s1
      exact Nat.not_le_of_gt hlt h
    | inr ht2 =>
      rw [ht2]
      apply @Nat.le_of_add_le_add_right (Nat.sub a b) (Nat.sub c d) (Nat.add b d)
      have hL : Nat.add (Nat.sub a b) (Nat.add b d) = Nat.add a d := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel ht1]
      have hR : Nat.add (Nat.sub c d) (Nat.add b d) = Nat.add c b := by
        rw [Nat.add_comm b d, ← Nat.add_assoc, Nat.sub_add_cancel ht2]
      rw [hL, hR]
      exact h

theorem Int.nat_le_of_subNatNat_le (a b c d : Nat) (h : Int.le (Int.subNatNat a b) (Int.subNatNat c d)) :
    Nat.le (Nat.add a d) (Nat.add c b) := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : Nat.ble b a = false ∨ Nat.ble b a = true := Bool.eq_false_or_eq_true (Nat.ble b a)
  have h2 : Nat.ble d c = false ∨ Nat.ble d c = true := Bool.eq_false_or_eq_true (Nat.ble d c)
  dsimp only [Int.subNatNat] at h
  cases h1 with
  | inl hf1 =>
    rw [hf1] at h
    have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf1
    cases h2 with
    | inl hf2 =>
      rw [hf2] at h
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hp1 : Nat.lt 0 (Nat.sub b a) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub b a) a
        rw [Nat.sub_add_cancel (Nat.le_of_lt hab), Nat.add_comm 1 a]; exact hab
      have hp2 : Nat.lt 0 (Nat.sub d c) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub d c) c
        rw [Nat.sub_add_cancel (Nat.le_of_lt hcd), Nat.add_comm 1 c]; exact hcd
      have hsub : Nat.le (Nat.sub d c) (Nat.sub b a) := by
        rw [← Nat.succ_pred_of_pos hp2, ← Nat.succ_pred_of_pos hp1]
        exact Nat.succ_le_succ h
      have hle : Nat.le (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add (Nat.sub d c) (Nat.add c a)) (Nat.add (Nat.sub b a) (Nat.add c a)) :=
          Nat.add_le_add_right hsub (Nat.add c a)
        rw [← Nat.add_assoc (Nat.sub d c) c a, Nat.sub_add_cancel (Nat.le_of_lt hcd)] at s1
        rw [Nat.add_comm c a, ← Nat.add_assoc (Nat.sub b a) a c, Nat.sub_add_cancel (Nat.le_of_lt hab)] at s1
        rw [Nat.add_comm d a, Nat.add_comm b c] at s1
        exact s1
      exact Nat.not_le_of_gt hlt hle
    | inr ht2 =>
      have hle : Nat.le (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add a d) (Nat.add b c) := Nat.add_le_add (Nat.le_of_lt hab) ht2
        rw [Nat.add_comm b c] at s1; exact s1
      exact Nat.not_le_of_gt hlt hle
  | inr ht1 =>
    rw [ht1] at h
    cases h2 with
    | inl hf2 => rw [hf2] at h; exact Bool.false_ne_true h
    | inr ht2 =>
      rw [ht2] at h
      have hle : Nat.le (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add (Nat.sub a b) (Nat.add b d)) (Nat.add (Nat.sub c d) (Nat.add b d)) :=
          Nat.add_le_add_right h (Nat.add b d)
        rw [← Nat.add_assoc (Nat.sub a b) b d, Nat.sub_add_cancel ht1] at s1
        rw [Nat.add_comm b d, ← Nat.add_assoc (Nat.sub c d) d b, Nat.sub_add_cancel ht2] at s1
        exact s1
      exact Nat.not_le_of_gt hlt hle
