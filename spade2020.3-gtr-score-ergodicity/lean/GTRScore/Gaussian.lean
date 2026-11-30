import GTRScore.Defs

noncomputable section
open scoped RealInnerProductSpace

namespace GTRScore

/-- The radial estimate in Theorem 3. The vector v is A w, while h is
A mu plus the likelihood score. -/
theorem gaussian_radial_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v h g : E) (a C : ℝ)
    (hscore : g = -v + h)
    (hcoercive : a * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ)
    (herror : ‖h‖ ≤ C) :
    ⟪w, g⟫_ℝ ≤ -a * ‖w‖ ^ 2 + C * ‖w‖ := by
  have hh : ⟪w, h⟫_ℝ ≤ C * ‖w‖ := by
    calc
      ⟪w, h⟫_ℝ ≤ ‖w‖ * ‖h‖ := real_inner_le_norm w h
      _ ≤ ‖w‖ * C := mul_le_mul_of_nonneg_left herror (norm_nonneg _)
      _ = C * ‖w‖ := by ring
  rw [hscore, inner_add_right, inner_neg_right]
  linarith

/-- The gradient-norm estimate in Theorem 3. -/
theorem gaussian_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v h g : E) (b C : ℝ)
    (hscore : g = -v + h)
    (hop : ‖v‖ ≤ b * ‖w‖) (herror : ‖h‖ ≤ C) :
    ‖g‖ ≤ b * ‖w‖ + C := by
  rw [hscore]
  calc
    ‖-v + h‖ ≤ ‖-v‖ + ‖h‖ := norm_add_le _ _
    _ = ‖v‖ + ‖h‖ := by rw [norm_neg]
    _ ≤ b * ‖w‖ + C := add_le_add hop herror

/-- Scalar arithmetic behind the curvature estimate; its hypotheses are
exactly the preceding two estimates and the displayed radius cutoff. -/
theorem scalar_contour_bound (a b C r n d : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r) (hn : 0 < n)
    (hcut : 2 * C ≤ a * r)
    (hd : d ≤ -a * r ^ 2 + C * r)
    (hnorm : n ≤ b * r + C) :
    d / (r * n) ≤ -a / (2 * b + a) := by
  have hden : 0 < 2 * b + a := by linarith
  have hc := mul_le_mul_of_nonneg_right hcut hr.le
  have hd2 : d ≤ -(a / 2) * r ^ 2 := by nlinarith
  have hn2 : r * n ≤ (b + a / 2) * r ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm hr.le
    nlinarith
  have hleft := mul_le_mul_of_nonneg_right hd2 hden.le
  have hright := mul_le_mul_of_nonneg_left hn2 ha.le
  apply (div_le_div_iff₀ (mul_pos hr hn) hden).2
  nlinarith

/-- The full finite-radius version of Theorem 3. It implies both
Jarner--Hansen analytic criteria, without mentioning a Markov kernel. -/
theorem gaussian_thresholds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v h g : E) (a b C M : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hscore : g = -v + h)
    (hcoercive : a * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ)
    (hop : ‖v‖ ≤ b * ‖w‖) (herror : ‖h‖ ≤ C)
    (hcut : max 1 (max (2 * C / a) (2 * M / a)) ≤ ‖w‖) :
    g ≠ 0 ∧ radialScore w g ≤ -M ∧
      contourScore w g ≤ -a / (2 * b + a) ∧ -a / (2 * b + a) < 0 := by
  have hr1 : (1 : ℝ) ≤ ‖w‖ := (le_max_left _ _).trans hcut
  have hr : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hr1
  have hca : 2 * C / a ≤ ‖w‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hcut)
  have hma : 2 * M / a ≤ ‖w‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hcut)
  have hc : 2 * C ≤ a * ‖w‖ := by
    have := (div_le_iff₀ ha).1 hca
    nlinarith
  have hm : 2 * M ≤ a * ‖w‖ := by
    have := (div_le_iff₀ ha).1 hma
    nlinarith
  have hd := gaussian_radial_bound w v h g a C hscore hcoercive herror
  have hn := gaussian_norm_bound w v h g b C hscore hop herror
  have hcm := mul_le_mul_of_nonneg_right hc hr.le
  have hd2 : ⟪w, g⟫_ℝ ≤ -(a / 2) * ‖w‖ ^ 2 := by nlinarith
  have hdneg : ⟪w, g⟫_ℝ < 0 := by
    have hp : 0 < (a / 2) * ‖w‖ ^ 2 := by positivity
    linarith
  have hg : g ≠ 0 := by
    intro hz
    simp only [hz, inner_zero_right] at hdneg
    exact (lt_irrefl 0) hdneg
  refine ⟨hg, ?_, ?_, ?_⟩
  · unfold radialScore
    apply (div_le_iff₀ hr).2
    have hmm := mul_le_mul_of_nonneg_right hm hr.le
    nlinarith
  · unfold contourScore
    exact scalar_contour_bound a b C ‖w‖ ‖g‖ ⟪w, g⟫_ℝ
      ha hb hr (norm_pos_iff.2 hg) hc hd hn
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) (by linarith)

/-- Corollary 4: the analytic tail and contour conditions as quantified
statements, ready for the cited Jarner--Hansen theorem. No convergence
theorem is postulated or smuggled into the hypotheses. -/
theorem posterior_tail_certificate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v h g : E → E) (a b C : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hscore : ∀ w, g w = -v w + h w)
    (hcoercive : ∀ w, a * ‖w‖ ^ 2 ≤ ⟪w, v w⟫_ℝ)
    (hop : ∀ w, ‖v w‖ ≤ b * ‖w‖)
    (herror : ∀ w, ‖h w‖ ≤ C) :
    (∀ M : ℝ, 0 < M → ∃ R : ℝ, 0 < R ∧
      ∀ w, R ≤ ‖w‖ → radialScore w (g w) ≤ -M) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ w, R ≤ ‖w‖ →
      contourScore w (g w) ≤ -a / (2 * b + a)) := by
  constructor
  · intro M hM
    refine ⟨max 1 (max (2 * C / a) (2 * M / a)),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro w hw
    exact (gaussian_thresholds w (v w) (h w) (g w) a b C M ha hb hC hM.le
      (hscore w) (hcoercive w) (hop w) (herror w) hw).2.1
  · refine ⟨max 1 (max (2 * C / a) (2 * (0 : ℝ) / a)),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro w hw
    exact (gaussian_thresholds w (v w) (h w) (g w) a b C 0 ha hb hC le_rfl
      (hscore w) (hcoercive w) (hop w) (herror w) hw).2.2.1

end GTRScore
