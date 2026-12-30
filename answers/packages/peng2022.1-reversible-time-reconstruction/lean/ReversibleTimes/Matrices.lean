module

public import ReversibleTimes.Modes

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Matrix.Norms.L2Operator
namespace ReversibleTimes

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem integrated_pair_exact (S : Matrix κ κ ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    integratedPair S θ t = pairOperator S θ t := by
  apply cfc_congr
  intro z hz
  change pairHistory (-z) θ t = Real.exp (2 * t * z) / (1 - θ * z)
  rw [pair_history_exact (by linarith [hs z hz]) hθ]
  dsimp [pairMode]
  congr 1 <;> ring

theorem log_pair_operator (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    CFC.log (pairOperator S θ t) =
      cfc (fun z : ℝ => 2 * t * z - Real.log (1 - θ * z)) S := by
  let f : ℝ → ℝ := fun z => Real.exp (2 * t * z) / (1 - θ * z)
  have hf : ContinuousOn f (spectrum ℝ S) := S.finite_real_spectrum.continuousOn f
  have hl : ContinuousOn Real.log (f '' spectrum ℝ S) :=
    (S.finite_real_spectrum.image f).continuousOn Real.log
  calc
    CFC.log (pairOperator S θ t) = cfc (fun z => Real.log (f z)) S :=
      (cfc_comp' (p := IsSelfAdjoint) Real.log f S hl hf hS).symm
    _ = _ := by
      apply cfc_congr
      intro z hz
      have hproduct : θ * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (hs z hz)
      have hd : 0 < 1 - θ * z := by linarith
      dsimp [f]
      rw [Real.log_div (Real.exp_ne_zero _) hd.ne', Real.log_exp]

/-- Matrix logs are observable functions; no common eigenbasis is assumed between models. -/
theorem log_pair_difference (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t s : ℝ) :
    CFC.log (pairOperator S θ s) - CFC.log (pairOperator S θ t) =
      (2 * (s - t)) • S := by
  rw [log_pair_operator S hS hθ hs, log_pair_operator S hS hθ hs,
    ← cfc_sub _ _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _)]
  calc
    _ = cfc (fun z : ℝ => (2 * (s - t)) * z) S := by
      apply cfc_congr
      intro z hz
      ring
    _ = _ := cfc_const_mul_id _ S hS

omit [DecidableEq κ] in
theorem weighted_rate_smul (π : κ → ℝ) (S : Matrix κ κ ℝ) (c : ℝ) :
    weightedRate π (c • S) = c * weightedRate π S := by
  unfold weightedRate
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc
    -(∑ i, π i * (c * S i i)) = -(c * ∑ i, π i * S i i) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by ring

/-- Normalized substitution generator recovered from any two unequal pair ages. -/
theorem recover_generator_exact (π : κ → ℝ) (S : Matrix κ κ ℝ)
    (hS : S.IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hn : weightedRate π S = 1)
    {t s : ℝ} (hts : t ≠ s) :
    recoverGenerator π (pairOperator S θ t) (pairOperator S θ s) = S := by
  have hk : 2 * (s - t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hts))
  rw [recoverGenerator, log_pair_difference S hS hθ hs, weighted_rate_smul, hn, mul_one,
    smul_smul, inv_mul_cancel₀ hk, one_smul]

theorem unequal_age_operators (π : κ → ℝ) (S : Matrix κ κ ℝ)
    (hS : S.IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hn : weightedRate π S = 1)
    {t s : ℝ} (hts : t ≠ s) : pairOperator S θ t ≠ pairOperator S θ s := by
  intro he
  have hd := log_pair_difference S hS hθ hs t s
  rw [he, sub_self] at hd
  have hh := congrArg (weightedRate π) hd
  rw [weighted_rate_smul, hn] at hh
  simp [weightedRate] at hh
  exact hts (by linarith)

/-- The unknown-generator theorem compares competing models through observed matrices only. -/
theorem unknown_generator_identified (π : κ → ℝ) (S R : Matrix κ κ ℝ)
    (hS : S.IsHermitian) (hR : R.IsHermitian) {θ η t s v w : ℝ}
    (hθ : 0 < θ) (hη : 0 < η)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hr : ∀ z ∈ spectrum ℝ R, z ≤ 0)
    (hnS : weightedRate π S = 1) (hnR : weightedRate π R = 1) (hts : t ≠ s)
    (h₁ : pairOperator S θ t = pairOperator R η v)
    (h₂ : pairOperator S θ s = pairOperator R η w) : S = R := by
  have hvw : v ≠ w := by
    intro hv
    have he : pairOperator S θ t = pairOperator S θ s := by rw [h₁, h₂, hv]
    exact unequal_age_operators π S hS hθ hs hnS hts he
  calc
    S = recoverGenerator π (pairOperator S θ t) (pairOperator S θ s) :=
      (recover_generator_exact π S hS hθ hs hnS hts).symm
    _ = recoverGenerator π (pairOperator R η v) (pairOperator R η w) := by rw [h₁, h₂]
    _ = R := recover_generator_exact π R hR hη hr hnR hvw

/-- Equality of observed matrices gives equality of each mode at the recovered generator. -/
theorem operator_modes_equal (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ η t s decay : ℝ} (hdecay : -decay ∈ spectrum ℝ S)
    (he : pairOperator S θ t = pairOperator S η s) :
    pairMode decay θ t = pairMode decay η s := by
  have heq := eqOn_of_cfc_eq_cfc he
    (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _) hS
  have h := heq hdecay
  simpa [pairMode, mul_neg, sub_neg_eq_add, mul_comm, mul_left_comm, mul_assoc] using h

theorem one_rate_operators_iff (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {decay θ η t s : ℝ} (hdecayS : -decay ∈ spectrum ℝ S)
    (hspec : ∀ z ∈ spectrum ℝ S, z = 0 ∨ z = -decay) :
    pairOperator S θ t = pairOperator S η s ↔ pairMode decay θ t = pairMode decay η s := by
  constructor
  · exact operator_modes_equal S hS hdecayS
  · intro h
    apply cfc_congr
    intro z hz
    rcases hspec z hz with hz | hz
    · subst z
      simp
    · subst z
      simpa [pairMode, mul_neg, sub_neg_eq_add, mul_comm, mul_left_comm, mul_assoc] using h

theorem known_generator_parameters_identified (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {a b θ η t s : ℝ} (ha : 0 < a) (hab : a < b)
    (haS : -a ∈ spectrum ℝ S) (hbS : -b ∈ spectrum ℝ S)
    (hθ : 0 < θ) (hη : 0 < η) (he : pairOperator S θ t = pairOperator S η s) :
    θ = η ∧ t = s := by
  exact two_modes_identify ha hab hθ hη
    (operator_modes_equal S hS haS he) (operator_modes_equal S hS hbS he)

/-- The complete two-pair inverse in the distinct-rate case, with no shared spectral basis. -/
theorem unknown_parameters_identified (π : κ → ℝ) (S R : Matrix κ κ ℝ)
    (hS : S.IsHermitian) (hR : R.IsHermitian) {a b θ η t s v w : ℝ}
    (ha : 0 < a) (hab : a < b)
    (haS : -a ∈ spectrum ℝ S) (hbS : -b ∈ spectrum ℝ S)
    (hθ : 0 < θ) (hη : 0 < η)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hr : ∀ z ∈ spectrum ℝ R, z ≤ 0)
    (hnS : weightedRate π S = 1) (hnR : weightedRate π R = 1) (hts : t ≠ s)
    (h₁ : pairOperator S θ t = pairOperator R η v)
    (h₂ : pairOperator S θ s = pairOperator R η w) :
    S = R ∧ θ = η ∧ t = v ∧ s = w := by
  have hSR := unknown_generator_identified π S R hS hR hθ hη hs hr hnS hnR hts h₁ h₂
  subst R
  obtain ⟨hθη, htv⟩ := known_generator_parameters_identified S hS ha hab haS hbS hθ hη h₁
  obtain ⟨_, hsw⟩ := known_generator_parameters_identified S hS ha hab haS hbS hθ hη h₂
  exact ⟨rfl, hθη, htv, hsw⟩

end ReversibleTimes
