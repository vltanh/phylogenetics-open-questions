import FixedK80.HKYCore

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 2500000
noncomputable section
open FixedK80 MeasureTheory

namespace FixedHKY

theorem kernel_affine (P : Parameters) (b c d : ℝ) (i j : Fin 4) :
    kernel P b c d i j = kernel P 0 0 0 i j +
      velocity P 1 0 0 i j*b + velocity P 0 1 0 i j*c + velocity P 0 0 1 i j*d := by
  fin_cases i <;> fin_cases j <;> norm_num [kernel, velocity, mass] <;> ring

theorem velocity_linear (P : Parameters) (db dc dd : ℝ) (i j : Fin 4) :
    velocity P db dc dd i j =
      velocity P 1 0 0 i j*db + velocity P 0 1 0 i j*dc + velocity P 0 0 1 i j*dd := by
  fin_cases i <;> fin_cases j <;> norm_num [velocity] <;> ring

theorem kernel_row_sum (P : Parameters) (b c d : ℝ) (i : Fin 4) :
    ∑ j, kernel P b c d i j = 1 := by
  fin_cases i <;> norm_num [kernel, mass, Fin.sum_univ_succ] <;> ring

theorem stationary_sum (P : Parameters) : ∑ i, stationary P i = 1 := by
  norm_num [stationary, Fin.sum_univ_succ]
  ring

theorem stationary_pos (P : Parameters) (i : Fin 4) : 0 < stationary P i := by
  have hp := P.p_pos
  have hx := P.x_pos
  have hy := P.y_pos
  have hq := sub_pos.mpr P.p_lt_one
  have hxq := sub_pos.mpr P.x_lt_one
  have hyq := sub_pos.mpr P.y_lt_one
  fin_cases i <;> dsimp [stationary] <;> positivity

theorem kernel_stationary (P : Parameters) (b c d : ℝ) (j : Fin 4) :
    ∑ i, stationary P i*kernel P b c d i j = stationary P j := by
  fin_cases j <;> norm_num [kernel, stationary, mass, Fin.sum_univ_succ] <;> ring

theorem kernel_reversible (P : Parameters) (b c d : ℝ) (i j : Fin 4) :
    stationary P i*kernel P b c d i j = stationary P j*kernel P b c d j i := by
  fin_cases i <;> fin_cases j <;> norm_num [kernel, stationary, mass] <;> ring

theorem kernel_mul (P : Parameters) (b c d B C D : ℝ) :
    kernel P b c d * kernel P B C D = kernel P (b*B) (c*C) (d*D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kernel, mass, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem transition_semigroup (P : Parameters) (s t : ℝ) :
    transition P (s+t) = transition P s * transition P t := by
  rw [transition, transition, transition, kernel_mul]
  congr 1
  · simp [slow, Real.exp_add, mul_comm]
  · simp [fast, mul_add, Real.exp_add]
  · simp [fast, mul_add, Real.exp_add]

theorem transition_at_zero (P : Parameters) : transition P 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transition, kernel, mass, slow, fast, Matrix.one_apply] <;> ring

theorem transition_pos (P : Parameters) {s : ℝ} (hs : 0 < s) (i j : Fin 4) :
    0 < transition P s i j := by
  have hp := P.p_pos
  have hx := P.x_pos
  have hy := P.y_pos
  have hq : 0 < 1-P.p := sub_pos.mpr P.p_lt_one
  have hq1 : 1-P.p < 1 := by linarith
  have hxq : 0 < 1-P.x := sub_pos.mpr P.x_lt_one
  have hyq : 0 < 1-P.y := sub_pos.mpr P.y_lt_one
  have hb : 0 < slow s := Real.exp_pos _
  have hc : 0 < fast P.aR s := Real.exp_pos _
  have hd : 0 < fast P.aY s := Real.exp_pos _
  have hb1 : 0 < 1-slow s := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith : -s < 0))
  have hz := mass_pos P.p_pos P.p_lt_one hb.le
  have hw := mass_pos hq hq1 hb.le
  have hf := (conditional_bounds P.p_pos P.p_lt_one P.aR_ge_one hs).2.2
  have hg := (conditional_bounds hq hq1 P.aY_ge_one hs).2.2
  fin_cases i <;> fin_cases j <;> dsimp [transition, kernel] <;>
    first
    | exact add_pos (mul_pos hx hz) (mul_pos hxq hc)
    | exact mul_pos hxq hf
    | exact mul_pos (mul_pos hq hy) hb1
    | exact mul_pos (mul_pos hq hyq) hb1
    | exact mul_pos hx hf
    | exact add_pos (mul_pos hxq hz) (mul_pos hx hc)
    | exact mul_pos (mul_pos hp hx) hb1
    | exact mul_pos (mul_pos hp hxq) hb1
    | exact add_pos (mul_pos hy hw) (mul_pos hyq hd)
    | exact mul_pos hyq hg
    | exact mul_pos hy hg
    | exact add_pos (mul_pos hyq hw) (mul_pos hy hd)

theorem transition_nonneg (P : Parameters) {s : ℝ} (hs : 0 ≤ s) (i j : Fin 4) :
    0 ≤ transition P s i j := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    rw [transition_at_zero]
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  · exact (transition_pos P h i j).le

theorem transition_hasDerivAt (P : Parameters) (s : ℝ) (i j : Fin 4) :
    HasDerivAt (fun u => transition P u i j)
      (velocity P (-slow s) (-P.aR*fast P.aR s) (-P.aY*fast P.aY s) i j) s := by
  have hb : HasDerivAt slow (-slow s) s := by
    change HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s
    convert (hasDerivAt_id s).neg.exp using 1 <;> simp [id, Pi.neg_apply] <;> ring
  have hc : HasDerivAt (fast P.aR) (-P.aR*fast P.aR s) s := by
    change HasDerivAt (fun u : ℝ => Real.exp (-P.aR*u))
      (-P.aR*Real.exp (-P.aR*s)) s
    convert ((hasDerivAt_id s).const_mul (-P.aR)).exp using 1 <;> simp [id, Pi.neg_apply] <;> ring
  have hd : HasDerivAt (fast P.aY) (-P.aY*fast P.aY s) s := by
    change HasDerivAt (fun u : ℝ => Real.exp (-P.aY*u))
      (-P.aY*Real.exp (-P.aY*s)) s
    convert ((hasDerivAt_id s).const_mul (-P.aY)).exp using 1 <;> simp [id, Pi.neg_apply] <;> ring
  have h := (((hb.const_mul (velocity P 1 0 0 i j)).const_add
      (kernel P 0 0 0 i j)).add (hc.const_mul (velocity P 0 1 0 i j))).add
        (hd.const_mul (velocity P 0 0 1 i j))
  have hf : (fun u => kernel P 0 0 0 i j + velocity P 1 0 0 i j*slow u +
      velocity P 0 1 0 i j*fast P.aR u + velocity P 0 0 1 i j*fast P.aY u) =
      (fun u => transition P u i j) := by
    funext u
    exact (kernel_affine P (slow u) (fast P.aR u) (fast P.aY u) i j).symm
  change HasDerivAt (fun u => kernel P 0 0 0 i j + velocity P 1 0 0 i j*slow u +
      velocity P 0 1 0 i j*fast P.aR u + velocity P 0 0 1 i j*fast P.aY u)
    (velocity P 1 0 0 i j*(-slow s) + velocity P 0 1 0 i j*(-P.aR*fast P.aR s) +
      velocity P 0 0 1 i j*(-P.aY*fast P.aY s)) s at h
  rw [hf, ← velocity_linear P (-slow s) (-P.aR*fast P.aR s)
      (-P.aY*fast P.aY s) i j] at h
  exact h

theorem generator_derivative (P : Parameters) (i j : Fin 4) :
    HasDerivAt (fun s => transition P s i j) (generator P i j) 0 := by
  simpa only [slow, fast, mul_zero, neg_zero, Real.exp_zero, mul_one, generator] using
    transition_hasDerivAt P 0 i j

theorem exchangeability_ge_one (P : Parameters) (i j : Fin 4) :
    1 ≤ exchangeability P i j := by
  have hq : 0 < 1-P.p := sub_pos.mpr P.p_lt_one
  unfold exchangeability
  split_ifs
  · apply (le_div_iff₀ P.p_pos).mpr
    linarith [P.aR_ge_one]
  · apply (le_div_iff₀ hq).mpr
    linarith [P.aY_ge_one]
  · exact le_rfl

/-- The concrete infinitesimal generator has exactly the TN93 exchangeabilities. -/
theorem generator_off_diagonal (P : Parameters) (i j : Fin 4) (hij : i ≠ j) :
    generator P i j = exchangeability P i j * stationary P j := by
  have hq : 0 < 1-P.p := sub_pos.mpr P.p_lt_one
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (norm_num [generator, velocity, exchangeability, stationary] <;>
        field_simp [ne_of_gt P.p_pos, ne_of_gt hq] <;> ring)

theorem generator_row_sum (P : Parameters) (i : Fin 4) :
    ∑ j, generator P i j = 0 := by
  fin_cases i <;> norm_num [generator, velocity, Fin.sum_univ_succ] <;> ring

theorem expected_substitution_rate_formula (P : Parameters) :
    expectedSubstitutionRate P = 2*(P.p*(1-P.p) +
      P.p*(P.aR-(1-P.p))*P.x*(1-P.x) +
      (1-P.p)*(P.aY-P.p)*P.y*(1-P.y)) := by
  norm_num [expectedSubstitutionRate, stationary, generator, velocity, Fin.sum_univ_succ]
  ring

theorem expected_substitution_rate_pos (P : Parameters) : 0 < expectedSubstitutionRate P := by
  have hp := P.p_pos
  have hx := P.x_pos
  have hy := P.y_pos
  have hq : 0 < 1-P.p := sub_pos.mpr P.p_lt_one
  have hxq : 0 < 1-P.x := sub_pos.mpr P.x_lt_one
  have hyq : 0 < 1-P.y := sub_pos.mpr P.y_lt_one
  have hR : 0 < P.aR-(1-P.p) := by linarith [P.aR_ge_one]
  have hY : 0 < P.aY-P.p := by linarith [P.aY_ge_one, P.p_lt_one]
  rw [expected_substitution_rate_formula]
  positivity

theorem hky_generator_off_diagonal (p x y κ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hκ : 1 ≤ κ)
    (i j : Fin 4) (hij : i ≠ j) :
    generator (ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) i j =
      (if (i.val < 2 ↔ j.val < 2) then κ else 1) *
        stationary (ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) j := by
  rw [generator_off_diagonal _ i j hij]
  congr 1
  have hq : 0 < 1-p := sub_pos.mpr hp1
  fin_cases i <;> fin_cases j <;>
    norm_num [exchangeability, ofHKY] <;>
    field_simp [ne_of_gt hp, ne_of_gt hq] <;> ring

theorem transversion_probability (P : Parameters) (B C D : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, if (i.val < 2 ↔ j.val < 2) then 0
      else stationary P i*kernel P B C D i j) = 2*P.p*(1-P.p)*(1-B) := by
  norm_num [stationary, kernel, mass, Fin.sum_univ_succ]
  ring

theorem matrix_score_eq_direct (P : Parameters) (B C D s : ℝ) :
    matrixScore P B C D s = directScore P B C D s := by
  have hp : P.p ≠ 0 := ne_of_gt P.p_pos
  have hx : P.x ≠ 0 := ne_of_gt P.x_pos
  have hy : P.y ≠ 0 := ne_of_gt P.y_pos
  have hq : 1-P.p ≠ 0 := ne_of_gt (sub_pos.mpr P.p_lt_one)
  have hxq : 1-P.x ≠ 0 := ne_of_gt (sub_pos.mpr P.x_lt_one)
  have hyq : 1-P.y ≠ 0 := ne_of_gt (sub_pos.mpr P.y_lt_one)
  have hpx : P.p*P.x ≠ 0 := mul_ne_zero hp hx
  have hpxq : P.p*(1-P.x) ≠ 0 := mul_ne_zero hp hxq
  have hqy : (1-P.p)*P.y ≠ 0 := mul_ne_zero hq hy
  have hqyq : (1-P.p)*(1-P.y) ≠ 0 := mul_ne_zero hq hyq
  norm_num [matrixScore, stationary, kernel, velocity, transition, Fin.sum_univ_succ]
  simp only [mul_div_mul_left _ _ hx, mul_div_mul_left _ _ hxq,
    mul_div_mul_left _ _ hy, mul_div_mul_left _ _ hyq,
    mul_div_mul_left _ _ hpx, mul_div_mul_left _ _ hpxq,
    mul_div_mul_left _ _ hqy, mul_div_mul_left _ _ hqyq]
  unfold directScore blockScore
  ring

/-- The channel score is the derivative of the actual sixteen-cell stationary
pair likelihood; the omitted root-frequency term is independent of distance. -/
theorem pair_likelihood_hasDerivAt (P : Parameters) (B C D : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (pairLikelihood P B C D) (matrixScore P B C D s) s := by
  unfold pairLikelihood matrixScore
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact ((transition_hasDerivAt P s i j).log
    (ne_of_gt (transition_pos P hs i j))).const_mul (stationary P i*kernel P B C D i j)

/-- Averaging the actual CTMC kernels is exactly the three-Laplace-coordinate model. -/
theorem probability_mixture_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Parameters) (M : ProbabilityRateLaw Ω μ) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin 4) :
    (∫ ω, transition P (t*M.rate ω) i j ∂μ) =
      kernel P (probabilityLaplace M 1 t) (probabilityLaplace M P.aR t)
        (probabilityLaplace M P.aY t) i j := by
  have hb : Integrable (fun ω => slow (t*M.rate ω)) μ := by
    simpa only [slow, neg_mul, neg_one_mul, one_mul, mul_assoc] using
      probability_laplace_integrable M (a := 1) (by norm_num) ht
  have hc : Integrable (fun ω => fast P.aR (t*M.rate ω)) μ := by
    simpa only [fast, neg_mul, mul_assoc] using
      probability_laplace_integrable M (a := P.aR) (by linarith [P.aR_ge_one]) ht
  have hd : Integrable (fun ω => fast P.aY (t*M.rate ω)) μ := by
    simpa only [fast, neg_mul, mul_assoc] using
      probability_laplace_integrable M (a := P.aY) (by linarith [P.aY_ge_one]) ht
  have hbInt : (∫ ω, slow (t*M.rate ω) ∂μ) = probabilityLaplace M 1 t := by
    simp only [probabilityLaplace, slow, neg_mul, neg_one_mul, one_mul, mul_assoc]
  have hcInt : (∫ ω, fast P.aR (t*M.rate ω) ∂μ) = probabilityLaplace M P.aR t := by
    simp only [probabilityLaplace, fast, neg_mul, mul_assoc]
  have hdInt : (∫ ω, fast P.aY (t*M.rate ω) ∂μ) = probabilityLaplace M P.aY t := by
    simp only [probabilityLaplace, fast, neg_mul, mul_assoc]
  have hmix (k e f g : ℝ) :
      (∫ ω, k+e*slow (t*M.rate ω)+f*fast P.aR (t*M.rate ω)+
        g*fast P.aY (t*M.rate ω) ∂μ) =
      k+e*probabilityLaplace M 1 t+f*probabilityLaplace M P.aR t+
        g*probabilityLaplace M P.aY t := by
    have h0 : Integrable (fun _ : Ω => k) μ := integrable_const _
    have h1 : Integrable (fun ω => k+e*slow (t*M.rate ω)) μ :=
      h0.add (hb.const_mul e)
    have h2 : Integrable (fun ω => k+e*slow (t*M.rate ω)+f*fast P.aR (t*M.rate ω)) μ :=
      h1.add (hc.const_mul f)
    rw [integral_add h2 (hd.const_mul g), integral_add h1 (hc.const_mul f),
      integral_add h0 (hb.const_mul e)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
      hbInt, hcInt, hdInt]
  calc
    (∫ ω, transition P (t*M.rate ω) i j ∂μ) =
        ∫ ω, kernel P 0 0 0 i j + velocity P 1 0 0 i j*slow (t*M.rate ω) +
          velocity P 0 1 0 i j*fast P.aR (t*M.rate ω) +
          velocity P 0 0 1 i j*fast P.aY (t*M.rate ω) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω =>
        kernel_affine P (slow (t*M.rate ω)) (fast P.aR (t*M.rate ω))
          (fast P.aY (t*M.rate ω)) i j)
    _ = kernel P 0 0 0 i j + velocity P 1 0 0 i j*probabilityLaplace M 1 t +
        velocity P 0 1 0 i j*probabilityLaplace M P.aR t +
        velocity P 0 0 1 i j*probabilityLaplace M P.aY t :=
      hmix _ _ _ _
    _ = _ := (kernel_affine P _ _ _ i j).symm

end FixedHKY
