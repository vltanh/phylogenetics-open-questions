import SequenceRebirth.Binomial

noncomputable section

namespace SequenceRebirth

theorem surviveWeight_derivative (death p t : ℝ) :
    HasDerivAt (surviveWeight death p)
      (growthExponent death p * surviveWeight death p t) t := by
  convert ((hasDerivAt_id t).const_mul (growthExponent death p)).exp using 1
  · rfl
  · simp only [mul_one, surviveWeight, id_eq]
    exact mul_comm _ _

theorem globalWeight_derivative (L : ℕ) (death p t : ℝ) :
    HasDerivAt (globalWeight L death p)
      (-globalExponent L death p * globalWeight L death p t) t := by
  convert ((hasDerivAt_id t).const_mul (-globalExponent L death p)).exp using 1
  · rfl
  · simp only [mul_one, globalWeight, id_eq]
    exact mul_comm _ _

theorem eraseWeight_derivative {death p t : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt (eraseWeight death p) (death * surviveWeight death p t) t := by
  have h := (((surviveWeight_derivative death p t).sub_const 1).const_mul (1 - p)).div_const p
  convert h using 1
  · rfl
  · unfold growthExponent
    field_simp [hp, sub_ne_zero.mpr (Ne.symm hp1)]
    <;> ring

theorem single_site_generator_identity {death p t : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    death * surviveWeight death p t =
      death + growthExponent death p * eraseWeight death p t := by
  unfold growthExponent eraseWeight
  field_simp [hp, sub_ne_zero.mpr (Ne.symm hp1)]
  <;> ring

theorem surviving_prefactor (L m : ℕ) (death p t : ℝ) :
    globalWeight L death p t * surviveWeight death p t ^ m =
      Real.exp ((-globalExponent L death p + growthExponent death p * m) * t) := by
  unfold globalWeight surviveWeight
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

theorem surviving_prefactor_derivative (L m : ℕ) (death p t : ℝ) :
    HasDerivAt (fun s => globalWeight L death p s * surviveWeight death p s ^ m)
      ((-globalExponent L death p + growthExponent death p * m) *
        (globalWeight L death p t * surviveWeight death p t ^ m)) t := by
  simp_rw [surviving_prefactor]
  convert ((hasDerivAt_id t).const_mul
    (-globalExponent L death p + growthExponent death p * m)).exp using 1
  · rfl
  · simp only [mul_one, id_eq]
    exact mul_comm _ _

/-- The actual scalar coefficient solves the backward killed-death equation,
including every possible positive number of deletions. -/
theorem deleted_coefficient_derivative (L m k : ℕ) {death p t : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt (fun s => globalWeight L death p s * surviveWeight death p s ^ m *
      eraseWeight death p s ^ (k + 1))
      ((-globalExponent L death p + growthExponent death p * (m + k + 1)) *
        (globalWeight L death p t * surviveWeight death p t ^ m *
          eraseWeight death p t ^ (k + 1)) +
       death * (k + 1) *
        (globalWeight L death p t * surviveWeight death p t ^ m * eraseWeight death p t ^ k)) t := by
  have h := (surviving_prefactor_derivative L m death p t).mul
    ((eraseWeight_derivative (death := death) (t := t) hp hp1).pow (k + 1))
  have hsite := single_site_generator_identity (death := death) (t := t) hp hp1
  convert h using 1
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [hsite]
  ring

theorem subsetWeight_initial (n m : ℕ) :
    subsetWeight 1 1 0 n m = if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · by_cases he : n = m
    · simp [subsetWeight, hmn, he]
    · have hsub : n - m ≠ 0 := by omega
      simp [subsetWeight, hmn, he, zero_pow hsub]
  · have he : n ≠ m := by omega
    simp [subsetWeight, hmn, he]

end SequenceRebirth
