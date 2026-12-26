import ThreeTaxonNewton.Model

noncomputable section
namespace ThreeTaxonNewton
open Set

theorem hasDerivAt_q₁ (x : ℝ) : HasDerivAt q₁ (2*x) x := by
  convert ((hasDerivAt_id x).pow 2).add_const 21 using 1 <;> first | rfl | (funext y; dsimp [q₁]; ring) | (simp only [id_eq] <;> ring)

theorem hasDerivAt_q₂ (x : ℝ) : HasDerivAt q₂ (217-168*x) x := by
  convert (((hasDerivAt_id x).const_mul 217).const_add 667).sub
    (((hasDerivAt_id x).pow 2).const_mul 84) using 1 <;> first | rfl | (funext y; dsimp [q₂, Pi.sub_apply]; ring) | (simp only [id_eq] <;> ring)

theorem hasDerivAt_q₃ (x : ℝ) : HasDerivAt q₃ (-43) x := by
  convert ((hasDerivAt_id x).const_mul 43).const_sub 133 using 1 <;> first | rfl | (funext y; dsimp [q₃]; ring) | ring

theorem hasDerivAt_numerator (x : ℝ) : HasDerivAt numerator (numeratorSlope x) x := by
  convert ((((((hasDerivAt_id x).pow 4).const_mul 43344).sub
    (((hasDerivAt_id x).pow 3).const_mul 225533)).add
    (((hasDerivAt_id x).pow 2).const_mul 229356)).sub
    ((hasDerivAt_id x).const_mul 62727)).add_const 3780 using 1 <;>
    first
    | rfl
    | (funext y; dsimp [numerator]; ring)
    | (dsimp [numeratorSlope]; ring)

theorem hasDerivAt_denominator (x : ℝ) :
    HasDerivAt denominator (denominatorSlope x) x := by
  convert ((hasDerivAt_q₁ x).mul (hasDerivAt_q₂ x)).mul (hasDerivAt_q₃ x)
    using 1 <;>
    first
    | rfl
    | (funext y; rfl)
    | (dsimp [denominatorSlope]; ring)

/-- A direct product-rule proof; no root-finding or numerical oracle is used. -/
theorem hasDerivAt_scaledLikelihood (x : ℝ) :
    HasDerivAt scaledLikelihood
      (2 * q₁ x^8 * q₂ x * q₃ x * numerator x) x := by
  convert (((hasDerivAt_q₁ x).pow 9).mul ((hasDerivAt_q₂ x).pow 2)).mul
    ((hasDerivAt_q₃ x).pow 2) using 1 <;>
    first
    | rfl
    | (funext y; rfl)
    | (dsimp [q₁, q₂, q₃, numerator]; ring)

theorem hasDerivAt_likelihood (x : ℝ) :
    HasDerivAt likelihood
      (likelihoodScale * (2*q₁ x^8*q₂ x*q₃ x*numerator x)) x := by
  have h := (hasDerivAt_scaledLikelihood x).const_mul likelihoodScale
  simpa only [← likelihood_factorization] using h

/-- The score is the derivative of the logarithm of the actual alignment probability. -/
theorem hasDerivAt_logLikelihood {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun z => Real.log (likelihood z)) (score x) x := by
  have h := (hasDerivAt_likelihood x).log (likelihood_pos hx).ne'
  convert h using 1
  rw [likelihood_factorization]
  obtain ⟨h₁,h₂,h₃⟩ := factors_pos hx
  dsimp [score, denominator, scaledLikelihood]
  field_simp [scale_pos.ne', h₁.ne', h₂.ne', h₃.ne']

theorem hasDerivAt_score {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt score (scoreSlope x) x := by
  exact ((hasDerivAt_numerator x).const_mul 2).div
    (hasDerivAt_denominator x) (denominator_pos hx).ne'

theorem scoreSlope_at_root {x : ℝ} (hx : x ∈ Icc 0 1) (hr : numerator x = 0) :
    deriv score x = 2*numeratorSlope x / denominator x := by
  rw [(hasDerivAt_score hx).deriv]
  unfold scoreSlope
  rw [hr]
  field_simp [(denominator_pos hx).ne']
  ring

theorem numerator_continuous : Continuous numerator := by
  unfold numerator
  fun_prop

theorem scaledLikelihood_continuous : Continuous scaledLikelihood := by
  unfold scaledLikelihood q₁ q₂ q₃
  fun_prop

/-- Sign change gives a root strictly inside its rational bracket. -/
theorem root_between {a b : ℝ} (hab : a < b)
    (ha : 0 < numerator a) (hb : numerator b < 0) :
    ∃ r ∈ Ioo a b, numerator r = 0 := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hab.le numerator_continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (numerator b) (numerator a) from ⟨hb.le,ha.le⟩)
  have har : a < r := by
    rcases lt_or_eq_of_le hr.1 with h | h
    · exact h
    · rw [← h] at he
      linarith
  have hrb : r < b := by
    rcases lt_or_eq_of_le hr.2 with h | h
    · exact h
    · rw [h] at he
      linarith
  exact ⟨r,⟨har,hrb⟩,he⟩

/-- A decreasing numerator crossing zero gives a strict likelihood peak.
The hypotheses are instantiated below by explicit polynomial inequalities. -/
theorem peak_from_root {a b r : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hr : r ∈ Ioo a b) (hz : numerator r = 0)
    (hanti : StrictAntiOn numerator (Icc a b)) :
    StrictPeak scaledLikelihood a b r := by
  have hpos {x : ℝ} (hx : x ∈ Icc a b) : 0 < 2*q₁ x^8*q₂ x*q₃ x := by
    obtain ⟨h₁,h₂,h₃⟩ := factors_pos (show x ∈ Icc 0 1 by
      exact ⟨le_trans ha hx.1, le_trans hx.2 hb⟩)
    positivity
  have hleft : StrictMonoOn scaledLikelihood (Icc a r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a r) scaledLikelihood_continuous.continuousOn
    intro x hx
    have hxi : x ∈ Ioo a r := by simpa only [interior_Icc] using hx
    have hn := hanti (show x ∈ Icc a b by constructor <;> linarith [hr.1,hr.2,hxi.1,hxi.2])
      ⟨hr.1.le,hr.2.le⟩ hxi.2
    rw [hz] at hn
    rw [(hasDerivAt_scaledLikelihood x).deriv]
    exact mul_pos (hpos (by constructor <;> linarith [hr.1,hr.2,hxi.1,hxi.2])) hn
  have hright : StrictAntiOn scaledLikelihood (Icc r b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r b) scaledLikelihood_continuous.continuousOn
    intro x hx
    have hxi : x ∈ Ioo r b := by simpa only [interior_Icc] using hx
    have hn := hanti ⟨hr.1.le,hr.2.le⟩
      (show x ∈ Icc a b by constructor <;> linarith [hr.1,hr.2,hxi.1,hxi.2]) hxi.1
    rw [hz] at hn
    rw [(hasDerivAt_scaledLikelihood x).deriv]
    exact mul_neg_of_pos_of_neg (hpos (by constructor <;> linarith [hr.1,hr.2,hxi.1,hxi.2])) hn
  refine ⟨hr,?_⟩
  intro x hx hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hleft ⟨hx.1,h.le⟩ ⟨hr.1.le,le_rfl⟩ h
  · exact hright ⟨le_rfl,hr.2.le⟩ ⟨h.le,hx.2⟩ h

theorem actual_peak {a b r : ℝ} (h : StrictPeak scaledLikelihood a b r) :
    StrictPeak likelihood a b r := by
  refine ⟨h.1,?_⟩
  intro x hx hne
  rw [likelihood_factorization, likelihood_factorization]
  exact mul_lt_mul_of_pos_left (h.2 x hx hne) scale_pos

end ThreeTaxonNewton
