module

public import RepresentativeLadder.Optimal

namespace RepresentativeLadder

open Finset

/-- A set meeting distinct pendant groups inherits every resolution
certified on their positions. -/
public theorem group_switch {r : ℕ} {X : Type} (group : X → Taxa r)
    (a b c : X) (hab : group a ≠ group b) (hac : group a ≠ group c)
    (hbc : group b ≠ group c)
    (ok : ¬ samePair (.inl false) (.inl true) (group a) (group b)) :
    shows (fan (Equiv.refl (Taxa r))) (group a) (group b) (group c) :=
  fan_shows _ _ _ _ hab hac hbc ok

/-- In balanced groups, the total number of ordered pairs in the same group
is at most the square of the number of leaves divided by the number of groups. -/
public theorem collisions (r t : ℕ) (d : Fin r → ℕ) (total : ∑ i, d i = t)
    (balanced : ∀ i, r * (d i - 1) ≤ t) :
    r * (∑ i, d i * (d i - 1)) ≤ t*t := by
  calc
    _ = ∑ i, d i * (r * (d i - 1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, d i * t := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (balanced i)
    _ = t*t := by rw [← sum_mul,total]

/-- At most two resolutions are lost per collision triple, even if all
three leaves are in one group. The remaining loss is one per free leaf. -/
public theorem cap_bound (r t : ℕ) (d : Fin r → ℕ) (total : ∑ i, d i = t)
    (balanced : ∀ i, r * (d i - 1) ≤ t) (hr : r ≤ t) :
    r * (t + t * (∑ i, d i * (d i - 1))) ≤ (t+2)*(t+1)*t := by
  have h := collisions r t d total balanced
  rw [mul_add,mul_left_comm r t, mul_comm t (r * _), ← add_mul]
  exact Nat.mul_le_mul_right _ (by nlinarith)

/-- Each triple with a repeated group has a unique topology inside
the pendant tree or a forced pair in that tree. -/
public theorem grouped_count (t different : ℕ) (hd : different ≤ t.choose 3 + 2*t.choose 2) :
    ((t+2).choose 3 + 2*different + t) +
      (2*(t.choose 3 + 2*t.choose 2 - different) + t) = 3*(t+2).choose 3 := by
  rw [Nat.choose_succ_succ (t+1) 2, Nat.choose_succ_succ t 1, Nat.choose_succ_succ t 2]
  simp only [show Nat.succ 1 = 2 by rfl, show Nat.succ 2 = 3 by rfl, Nat.choose_one_right]
  omega

end RepresentativeLadder
