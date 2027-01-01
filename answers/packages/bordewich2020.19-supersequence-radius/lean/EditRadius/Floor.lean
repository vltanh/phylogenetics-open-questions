module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem adjacent_cost {p l h a : ℕ} (hh : h ≤ p) (hm : p*a + h = l) (c : ℕ) :
    (p-h) * Nat.dist (p*c) (p*a) + h * Nat.dist (p*c) (p*(a+1)) =
      p * Nat.dist (p*c) l := by
  rw [Nat.mul_succ]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hh]
  rcases le_or_gt c a with hc | hc
  · have := Nat.mul_le_mul_left p hc
    have ha : Nat.dist (p*c) l = Nat.dist (p*c) (p*a) + h := by
      unfold Nat.dist
      omega
    have hb : Nat.dist (p*c) (p*a+p) = Nat.dist (p*c) l + (p-h) := by
      unfold Nat.dist
      omega
    rw [hb, ha]
    ring
  · have hc' := Nat.mul_le_mul_left p (show a+1 ≤ c from hc)
    rw [Nat.mul_succ] at hc'
    have ha : Nat.dist (p*c) (p*a) = Nat.dist (p*c) l + h := by
      unfold Nat.dist
      omega
    have hb : Nat.dist (p*c) l = Nat.dist (p*c) (p*a+p) + (p-h) := by
      unfold Nat.dist
      omega
    rw [ha, hb]
    ring

/-- **Lemma 28** (`lem:round`). Rounding to neighboring integers attains the length difference in expectation. -/
theorem adjacent_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E) :
    ∃ w : Count E → ℕ, mass w = p ∧
      ∀ c : Count E, bill w (sep p c) = p * Nat.dist (p*c.val) l := by
  let a : Count E := ⟨l/p, Nat.lt_succ_of_le (Nat.div_le_of_le_mul hl)⟩
  let h := l % p
  have hh : h < p := Nat.mod_lt l hp
  have hm : p*a.val + h = l := Nat.div_add_mod l p
  by_cases hz : h = 0
  · have ha : p*a.val = l := by omega
    refine ⟨fun e => if e = a then p else 0, by simp [mass], ?_⟩
    intro c
    simp [bill, ite_mul, sep, ha]
  have ha : a.val < E := lt_of_mul_lt_mul_left (show p*a.val < p*E by omega) (by omega)
  let b : Count E := ⟨a.val+1, Nat.succ_lt_succ ha⟩
  refine ⟨fun e => (if e = a then p-h else 0) + (if e = b then h else 0), ?_, ?_⟩
  · simp [mass, sum_add_distrib, Nat.sub_add_cancel hh.le]
  intro c
  simp [bill, add_mul, ite_mul, sum_add_distrib]
  exact adjacent_cost hh.le hm c.val

end EditRadius
