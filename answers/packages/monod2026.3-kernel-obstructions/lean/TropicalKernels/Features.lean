import TropicalKernels.Geometry

namespace TropicalKernels
open scoped BigOperators
noncomputable section

theorem centered_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) (a : ℝ) : centered (fun i => u i + a) = centered u := by
  classical
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext i
  simp only [centered, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hc]
  ring

theorem centered_projective_injective {ι : Type*} [Fintype ι] [Nonempty ι]
    (u v : ι → ℝ) :
    centered u = centered v ↔ ∃ a : ℝ, ∀ i, u i = v i + a := by
  constructor
  · intro h
    refine ⟨(∑ i, u i) / (Fintype.card ι : ℝ) -
      (∑ i, v i) / (Fintype.card ι : ℝ), ?_⟩
    intro i
    have hi := congrFun h i
    unfold centered at hi
    linarith
  · rintro ⟨a, h⟩
    have heq : u = fun i => v i + a := funext h
    rw [heq, centered_shift]

theorem centered_permutation {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (e : ι ≃ ι) : centered (u ∘ e) = centered u ∘ e := by
  funext i
  simp only [centered, Function.comp_def]
  rw [Equiv.sum_comp]

end
end TropicalKernels
