module

public import CriticalCensus.Boundary

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

/-- **Example 18** (`ex:erasure`). Reducible counterexample at spectral equality. -/
theorem erasure_threshold {b : ℕ} (hb : 2 ≤ b) :
    Below b (erasure (1 / Real.sqrt b)) ∧ AtBoundary b (erasure (1 / Real.sqrt b)) ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  obtain ⟨heq,hm,hf⟩ := critical_erasure hb
  let p : ℝ := 1 / Real.sqrt b
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hsq : 1 < Real.sqrt b := (Real.lt_sqrt zero_le_one).mpr (by simpa using hb')
  have hsq' : 0 < Real.sqrt b := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one hsq').mpr hsq
  have spec (z : ℂ) : z ∈ spectrum ℂ ((erasure p).map Complex.ofReal) ↔
      z = ↑p ∨ z = 1 := by
    change ¬ IsUnit (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
      (erasure p).map Complex.ofReal) ↔ _
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two, erasure,
      mul_eq_zero, sub_eq_zero]
  have hnorm : (b : ℝ) * ‖(p : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_of_nonneg hp.le]
    exact heq
  refine ⟨?_,⟨↑p, (spec _).mpr (Or.inl rfl), ?_, hnorm⟩,hm,hf⟩
  · intro z hz hz1
    rw [((spec z).mp hz).resolve_right hz1]
    exact hnorm.le
  · exact_mod_cast hp'.ne

end CriticalCensus
