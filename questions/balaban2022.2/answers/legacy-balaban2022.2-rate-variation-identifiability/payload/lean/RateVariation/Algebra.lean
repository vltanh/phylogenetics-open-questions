module

public import RateVariation.Defs

@[expose] public section

noncomputable section
namespace RateVariation

theorem recover_summarize (f : Counts) : recover (summarize f) = f := by
  cases f
  apply Counts.ext <;> simp only [recover, summarize, Counts.total] <;> ring

theorem summarize_recover (s : Summary) : summarize (recover s) = s := by
  cases s
  apply Summary.ext <;> simp only [recover, summarize, Counts.total] <;> ring

theorem joint_symmetric (ω : ℝ) (f : Counts) : (joint ω f).transpose = joint ω f := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem joint_row_sums (ω : ℝ) (f : Counts) :
    (∀ i : Fin 4, ∑ j : Fin 4, joint ω f i j =
      if i = 0 ∨ i = 1 then ω / 2 else (1 - ω) / 2) := by
  intro i
  fin_cases i <;>
    norm_num [joint, sameAT, sameCG, Fin.sum_univ_succ] <;> ring

theorem tk4_block_trace (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.oddDiag₁ + q.oddDiag₂ ω = q.evenDecay ω + 4 * q.z := by
  have hv : 1 - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold Rates.oddDiag₁ Rates.oddDiag₂ Rates.evenDecay
  field_simp [hv]
  <;> ring

theorem tk4_block_difference (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.oddDiag₂ ω - q.oddDiag₁ = (2 * ω - 1) * q.evenDecay ω := by
  have hv : 1 - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold Rates.oddDiag₁ Rates.oddDiag₂ Rates.evenDecay
  field_simp [hv]
  <;> ring

theorem tk4_mean_distance (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.meanDistance ω =
      (q.oddDiag₁ + q.oddDiag₂ ω +
        (8 * ω * (1 - ω) - 1) * q.evenDecay ω) / 4 := by
  have hv : 1 - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold Rates.meanDistance Rates.oddDiag₁ Rates.oddDiag₂ Rates.evenDecay
  field_simp [hv]
  <;> ring

theorem tk4_stationary_mean (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.meanDistance ω = 2 * ω * (q.x + q.y) + q.z := by
  have hv : 1 - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold Rates.meanDistance
  field_simp [hv]
  <;> ring

theorem inverseOdd_difference {«λ₁» «λ₂» x₁ x₂ m₁ m₂ : ℝ}
    (hEigen : «λ₁» ≠ «λ₂») :
    inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₂ - inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₁ =
      (x₂ - x₁) * (m₁ - m₂) / («λ₁» - «λ₂») := by
  unfold inverseOddDiag
  field_simp [sub_ne_zero.mpr hEigen]
  <;> ring

theorem inverseOdd_trace {«λ₁» «λ₂» x₁ x₂ m₁ m₂ : ℝ}
    (hEigen : «λ₁» ≠ «λ₂») (htrace : m₁ + m₂ = «λ₁» + «λ₂») :
    inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₁ + inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₂ = x₁ + x₂ := by
  have hm : m₂ = «λ₁» + «λ₂» - m₁ := by linarith
  rw [hm]
  unfold inverseOddDiag
  field_simp [sub_ne_zero.mpr hEigen]
  <;> ring

theorem gammaInverse_forward {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    gammaInverse α (gammaForward α x) = x := by
  have hp : 0 < 1 + x / α := by positivity
  have he : -(-α * Real.log (1 + x / α)) / α = Real.log (1 + x / α) := by
    field_simp [hα.ne']
    <;> ring
  simp only [gammaInverse, gammaForward, Real.log_exp, he, Real.exp_log hp]
  field_simp [hα.ne']
  <;> ring

theorem gammaForward_inverse {α «λ» : ℝ} (hα : 0 < α) (hEigen : 0 < «λ») :
    gammaForward α (gammaInverse α «λ») = «λ» := by
  have he : 1 + (α * (Real.exp (-Real.log «λ» / α) - 1)) / α =
      Real.exp (-Real.log «λ» / α) := by
    field_simp [hα.ne']
    <;> ring
  have he' : -α * (-Real.log «λ» / α) = Real.log «λ» := by
    field_simp [hα.ne']
    <;> ring
  simp only [gammaForward, gammaInverse, he, Real.log_exp, he', Real.exp_log hEigen]

theorem gammaForward_bounds {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < gammaForward α x ∧ gammaForward α x < 1 := by
  have harg : 1 < 1 + x / α := by linarith [div_pos hx hα]
  have hlog : 0 < Real.log (1 + x / α) := Real.log_pos harg
  have he : -α * Real.log (1 + x / α) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hα) hlog
  exact ⟨Real.exp_pos _, by
    simpa only [gammaForward, Real.exp_zero] using Real.exp_lt_exp.mpr he⟩

theorem gammaForward_strictAnti {α x y : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (hxy : x < y) : gammaForward α y < gammaForward α x := by
  have hx' : 0 < 1 + x / α := by positivity
  have harg : 1 + x / α < 1 + y / α := by
    exact add_lt_add_of_le_of_lt le_rfl ((div_lt_div_iff_of_pos_right hα).2 hxy)
  have hlog := Real.log_lt_log hx' harg
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hlog (neg_neg_of_pos hα))

theorem gammaInverse_eq_decay (α «λ» : ℝ) :
    gammaInverse α «λ» = decay (-Real.log «λ») (1 / α) := by
  simp only [gammaInverse, decay, div_eq_mul_inv, one_mul, inv_inv]
  ring

theorem decay_forward {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    decay (-Real.log (gammaForward α x)) (1 / α) = x := by
  rw [← gammaInverse_eq_decay]
  exact gammaInverse_forward hα hx

theorem complementaryRate_nonneg_iff {a b c r : ℝ} (hr : 0 < r) :
    0 ≤ complementaryRate a b c r ↔ admissible a b c r := by
  have hid : complementaryRate a b c r =
      (Real.exp (a * r) + Real.exp (b * r) - Real.exp (c * r) - 1) / (4 * r) := by
    unfold complementaryRate decay
    field_simp [hr.ne']
    <;> ring
  rw [hid, le_div_iff₀ (by positivity : 0 < 4 * r), zero_mul]
  unfold admissible
  constructor
  · intro h
    exact ⟨hr, by linarith⟩
  · rintro ⟨_, h⟩
    linarith

theorem known_shape_distance (p : SpectralTK4) {α : ℝ} (hα : 0 < α)
    (h₀ : 0 ≤ p.x₀) (h₁ : 0 ≤ p.x₁) (h₂ : 0 ≤ p.x₂) :
    correctedDistance p.ω (-Real.log (gammaForward α p.x₁))
      (-Real.log (gammaForward α p.x₂)) (-Real.log (gammaForward α p.x₀)) (1 / α) =
      p.meanDistance := by
  simp only [correctedDistance, SpectralTK4.meanDistance,
    decay_forward hα h₀, decay_forward hα h₁, decay_forward hα h₂]

theorem jc_joint_reconstruction («λ» : ℝ) : joint (1 / 2) (jcCounts «λ») = jcJoint «λ» := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [joint, jcCounts, jcJoint, sameAT, sameCG] <;> ring

theorem jc_summary («λ» : ℝ) :
    summarize (jcCounts «λ») =
      ⟨5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8⟩ := by
  apply Summary.ext <;> simp only [summarize, jcCounts, Counts.total] <;> ring

theorem jc_same_observation {α «λ» : ℝ} (hα : 0 < α) (hEigen : 0 < «λ») :
    gammaForward α ((4 / 3 : ℝ) * jcDistance α «λ») = «λ» := by
  have he : (4 / 3 : ℝ) * jcDistance α «λ» = gammaInverse α «λ» := by
    unfold jcDistance
    ring
  rw [he]
  exact gammaForward_inverse hα hEigen

end RateVariation
