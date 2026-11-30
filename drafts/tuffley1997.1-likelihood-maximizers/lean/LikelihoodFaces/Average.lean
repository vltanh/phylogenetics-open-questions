module

public import LikelihoodFaces.Weights

@[expose] public section

namespace LikelihoodFaces
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem sum_le_sum_aux {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) :
    (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_le_add (h i) ih

/-- A Bernoulli weighted average cannot exceed an upper bound on its coefficients. -/
theorem weighted_average_le {q : E → ℝ} (hq : Admissible q)
    (f : Finset E → ℝ) (B : ℝ) (hB : ∀ C, f C ≤ B) :
    (∑ C : Finset E, weight q C * f C) ≤ B := by
  calc
    (∑ C : Finset E, weight q C * f C) ≤
        ∑ C : Finset E, weight q C * B :=
      sum_le_sum_aux _ _ _ (fun C =>
        mul_le_mul_of_nonneg_left (hB C) (weight_nonneg hq C))
    _ = (∑ C : Finset E, weight q C) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [weight_sum, one_mul]

/-- Equality in the average occurs exactly when every positive-weight coefficient
attains the upper bound. No nonnegativity assumption on the coefficients is needed. -/
theorem weighted_average_eq_iff {q : E → ℝ} (hq : Admissible q)
    (f : Finset E → ℝ) (B : ℝ) (hB : ∀ C, f C ≤ B) :
    (∑ C : Finset E, weight q C * f C) = B ↔
      ∀ C, 0 < weight q C → f C = B := by
  constructor
  · intro havg C hC
    have hsum : (∑ D : Finset E, weight q D * (B - f D)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum, one_mul, havg, sub_self]
    have hnonneg : ∀ D, 0 ≤ weight q D * (B - f D) :=
      fun D => mul_nonneg (weight_nonneg hq D) (sub_nonneg.mpr (hB D))
    have hrest : 0 ≤ ∑ D ∈ (Finset.univ : Finset (Finset E)).erase C,
        weight q D * (B - f D) := by
      simpa using sum_le_sum_aux ((Finset.univ : Finset (Finset E)).erase C)
        (fun _ => 0) (fun D => weight q D * (B - f D)) hnonneg
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset E))
      (fun D => weight q D * (B - f D)) (Finset.mem_univ C)
    have hle := le_add_of_nonneg_right (a := weight q C * (B - f C)) hrest
    rw [hsplit, hsum] at hle
    have hz := le_antisymm hle (hnonneg C)
    have hd : B - f C = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hC)
    exact (sub_eq_zero.mp hd).symm
  · intro h
    calc
      (∑ C : Finset E, weight q C * f C) =
          ∑ C : Finset E, weight q C * B := by
        apply Finset.sum_congr rfl
        intro C _
        by_cases hp : 0 < weight q C
        · rw [h C hp]
        · have hz : weight q C = 0 :=
            le_antisymm (le_of_not_gt hp) (weight_nonneg hq C)
          simp [hz]
      _ = (∑ C : Finset E, weight q C) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [weight_sum, one_mul]

end
end LikelihoodFaces
