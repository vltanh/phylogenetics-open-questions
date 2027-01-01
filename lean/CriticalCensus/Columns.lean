module

public import CriticalCensus.Spectrum

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def column {d : ℕ} (M : Channel (d+1)) (n : ℕ) (j : Fin (d+1)) : Vec d :=
  fun i => (M^n) i.castSucc j - (M^n) (Fin.last d) j

private theorem column_step {d : ℕ} {M : Channel (d+1)} (b : ℕ) (hM : Stochastic M)
    (n : ℕ) (j : Fin (d+1)) :
    (dual b M).mulVec (column M n j) = Real.sqrt b • column M (n+1) j := by
  have hsum (i : Fin (d+1)) :
      (∑ k : Fin d, M i k.castSucc * column M n j k) =
        (M^(n+1)) i j - (M^n) (Fin.last d) j := by
    calc
      _ = ∑ k, M i k * ((M^n) k j - (M^n) (Fin.last d) j) := by
        rw [Fin.sum_univ_castSucc, sub_self, mul_zero, add_zero]
        rfl
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2, one_mul,
          pow_succ', Matrix.mul_apply]
  funext i
  simp only [Matrix.mulVec, dotProduct, dual, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, hsum, sub_sub_sub_cancel_right]
  rfl

theorem column_evolution {d : ℕ} {M : Channel (d+1)} (b : ℕ) (hM : Stochastic M)
    (n : ℕ) (j : Fin (d+1)) :
    ((dual b M)^n).mulVec (column M 0 j) = (Real.sqrt b)^n • column M n j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (dual b M), ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      column_step b hM, smul_smul, pow_succ]

theorem column_norm {d : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (n : ℕ) (j : Fin (d+1)) : ‖column M n j‖ ≤ 1 := by
  have hp : M^n ∈ Matrix.rowStochastic ℝ (Fin (d+1)) :=
    pow_mem (Matrix.mem_rowStochastic_iff_sum.mpr hM) n
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [column, Real.norm_eq_abs, abs_sub_le_iff]
  constructor <;>
    exact (sub_le_self _ (Matrix.nonneg_of_mem_rowStochastic hp)).trans
      (Matrix.le_one_of_mem_rowStochastic hp)

end CriticalCensus
