module

public import NetworkMoments.RowDefs
public import NetworkMoments.Moments

@[expose] public section

namespace NetworkMoments
open Finset
noncomputable section

theorem average_shift {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℚ) (c : ℚ) :
    average (fun w => (f w - c)^2) = variance f + (average f - c)^2 := by
  have hn : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [variance_eq_second_sub_square]
  simp only [average, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]
  ring

theorem shape_moments {S Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty Ω]
    (p : S → ℚ) (f : S → Ω → ℚ) (m v : S → ℚ)
    (hm : ∀ i, average (f i) = m i) (hv : ∀ i, variance (f i) = v i) :
    mixedMean p f = ∑ i, p i * m i ∧
    mixedVariance p f = ∑ i, p i * (v i + (m i - ∑ j, p j * m j)^2) := by
  have h : mixedMean p f = ∑ i, p i * m i := by simp only [mixedMean, hm]
  refine ⟨h, ?_⟩
  simp only [mixedVariance, h, average_shift, hm, hv]

end
end NetworkMoments
