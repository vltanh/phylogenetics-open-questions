module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

theorem transient_eigenvector {q b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hs : ¬ spectralBound (transientMatrix b M R)) :
    Expanding b M R := by
  classical
  unfold spectralBound at hs
  push Not at hs
  obtain ⟨z, hz, hz1⟩ := hs
  rw [← Matrix.spectrum_toLin'] at hz
  obtain ⟨x, hx⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  have he (i : Fin q) :
      z * x i = ∑ j, (transientMatrix b M R i j : ℂ) * x j :=
    congrFun hx.apply_eq_smul.symm i
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
  have hzero (i : Fin q) (hi : i ∈ R) : x i = 0 := by
    simpa [transientMatrix, hi, hz0] using he i
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx.2
  refine ⟨fun i => ‖x i‖, fun i => norm_nonneg _, ⟨a, norm_pos_iff.mpr ha⟩,
    fun i hi => by simp [hzero i hi], ?_⟩
  intro i hi
  have hi' : i ∉ R := fun h => norm_pos_iff.mp hi (hzero i h)
  calc
    ‖x i‖ < ‖z‖ * ‖x i‖ := lt_mul_of_one_lt_left hi hz1
    _ = ‖∑ j, (transientMatrix b M R i j : ℂ) * x j‖ := by rw [← norm_mul, he]
    _ ≤ ∑ j, ‖(transientMatrix b M R i j : ℂ) * x j‖ := norm_sum_le _ _
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ R
      · simp [hzero j hj]
      · simp only [transientMatrix, hi', hj, or_self, ite_false]
        rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM.1 i j)),
          mul_assoc]

end CriticalCensus
