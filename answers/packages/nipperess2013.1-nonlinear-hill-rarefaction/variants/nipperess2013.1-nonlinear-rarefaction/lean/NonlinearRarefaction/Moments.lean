import NonlinearRarefaction.Counting

noncomputable section
open scoped BigOperators

namespace NonlinearRarefaction

variable {α : Type}

/-- Exponentiating an additive tree score produces the local product used by the DP. -/
theorem weight_exp_score (g : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (s : ℝ)
    (S : Finset (Obs t)) :
    weight (fun a k => Real.exp (s * g a k)) t S = Real.exp (s * score g t S) := by
  induction t with
  | tip a n => rfl
  | fork a l r ihl ihr =>
    simp only [weight, score, ihl, ihr, mul_add, Real.exp_add]

/-- The fixed-scale statistic is strictly positive, including at zero entropy. -/
theorem pdOne_pos (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : Tree α) (S : Finset (Obs t)) : 0 < pdOne ell T m t S := by
  exact mul_pos hT (Real.exp_pos _)

/-- Paper Theorem 5: every real moment, not merely a transform of a mean entropy. -/
theorem exact_moment (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (s : ℝ) :
    moment ell T m t s = momentDP ell T m t s := by
  classical
  have hp (S : Finset (Obs t)) :
      pdOne ell T m t S ^ s =
        T ^ s * weight (fun a k => Real.exp (s * entropyTerm ell T m a k)) t S := by
    rw [pdOne, Real.mul_rpow hT.le (Real.exp_nonneg _), ← Real.exp_mul,
      weight_exp_score]
    congr 2
    ring
  unfold moment momentDP average
  simp_rw [hp]
  rw [← Finset.mul_sum, ← dp_correct, card_samples]

/-- Linearity of the finite average. -/
theorem average_add {β : Type*} (U : Finset β) (X Y : β → ℝ) :
    average U (fun x => X x + Y x) = average U X + average U Y := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_sub {β : Type*} (U : Finset β) (X Y : β → ℝ) :
    average U (fun x => X x - Y x) = average U X - average U Y := by
  simp [average, Finset.sum_sub_distrib, sub_div]

theorem average_mul {β : Type*} (U : Finset β) (c : ℝ) (X : β → ℝ) :
    average U (fun x => c * X x) = c * average U X := by
  simp only [average, ← Finset.mul_sum]
  ring

theorem average_const {β : Type*} (U : Finset β) (hU : U.Nonempty) (c : ℝ) :
    average U (fun _ => c) = c := by
  have hn : (U.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hU
  simp [average, hn]

/-- Paper Lemma 6: the variance is the second raw moment minus the squared first moment. -/
theorem variance_eq {β : Type*} (U : Finset β) (hU : U.Nonempty) (X : β → ℝ) :
    variance U X = average U (fun x => X x ^ 2) - (average U X) ^ 2 := by
  have hfun : (fun x => (X x - average U X) ^ 2) =
      (fun x => (X x ^ 2 - (2 * average U X) * X x) + (average U X) ^ 2) := by
    funext x
    ring
  rw [variance, hfun, average_add, average_sub, average_mul, average_const U hU]
  ring

/-- Paper Lemma 6, specialization: two DP evaluations give the variance of realized q=1 diversity. -/
theorem exact_variance (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    variance (samples t m) (pdOne ell T m t) =
      momentDP ell T m t 2 - (momentDP ell T m t 1) ^ 2 := by
  rw [variance_eq _ (samples_nonempty t hm)]
  have h1 := exact_moment ell hT m t 1
  have h2 := exact_moment ell hT m t 2
  simp only [moment, Real.rpow_one, Real.rpow_two] at h1 h2
  rw [h1, h2]

/-- Jensen's inequality for a nonempty finite uniform sample. -/
theorem average_exp_le {β : Type*} (U : Finset β) (hU : U.Nonempty) (X : β → ℝ) :
    Real.exp (average U X) ≤ average U (fun x => Real.exp (X x)) := by
  have hn : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  have hw : ∑ i ∈ U, (U.card : ℝ)⁻¹ = 1 := by simp [ne_of_gt hn]
  have hj := convexOn_exp.map_sum_le
    (t := U) (w := fun _ => (U.card : ℝ)⁻¹) (p := X)
    (fun _ _ => inv_nonneg.mpr hn.le) hw (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum, average, div_eq_mul_inv, mul_comm] using hj

/-- Equality in the preceding inequality is exactly constancy of the score on all sampled subsets. -/
theorem average_exp_eq_iff {β : Type*} (U : Finset β) (hU : U.Nonempty) (X : β → ℝ) :
    Real.exp (average U X) = average U (fun x => Real.exp (X x)) ↔
      ∀ ⦃i⦄, i ∈ U → ∀ ⦃j⦄, j ∈ U → X i = X j := by
  have hn : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  have hw : ∑ i ∈ U, (U.card : ℝ)⁻¹ = 1 := by simp [ne_of_gt hn]
  have hj := strictConvexOn_exp.map_sum_eq_iff_of_pos
    (t := U) (w := fun _ => (U.card : ℝ)⁻¹) (p := X)
    (fun _ _ => inv_pos.mpr hn) hw (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum, average, div_eq_mul_inv, mul_comm] using hj

/-- Paper Theorem 7: transforming the expected branch profile is downward biased
relative to the actual rarefaction mean on a clock tree. Jensen's inequality is classical. -/
theorem profile_le_mean (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    transformedProfile ell T m t ≤ average (samples t m) (pdOne ell T m t) := by
  unfold transformedProfile pdOne
  rw [average_mul]
  exact mul_le_mul_of_nonneg_left
    (average_exp_le _ (samples_nonempty t hm) (score (entropyTerm ell T m) t)) hT.le

/-- Paper Theorem 7, sharp equality criterion. -/
theorem profile_eq_mean_iff (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    transformedProfile ell T m t = average (samples t m) (pdOne ell T m t) ↔
      ∀ ⦃S⦄, S ∈ samples t m → ∀ ⦃R⦄, R ∈ samples t m →
        score (entropyTerm ell T m) t S = score (entropyTerm ell T m) t R := by
  unfold transformedProfile pdOne
  rw [average_mul, mul_right_inj' (ne_of_gt hT)]
  exact average_exp_eq_iff _ (samples_nonempty t hm) _

/-- Paper Theorem 7, strict form for any two possible samples of unequal entropy. -/
theorem profile_lt_mean (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t)
    (S R : Finset (Obs t)) (hS : S ∈ samples t m) (hR : R ∈ samples t m)
    (hne : score (entropyTerm ell T m) t S ≠ score (entropyTerm ell T m) t R) :
    transformedProfile ell T m t < average (samples t m) (pdOne ell T m t) := by
  have hle := profile_le_mean ell hT m t hm
  by_contra hnot
  have heq := le_antisymm hle (le_of_not_gt hnot)
  exact hne ((profile_eq_mean_iff ell hT m t hm).mp heq hS hR)

end NonlinearRarefaction
