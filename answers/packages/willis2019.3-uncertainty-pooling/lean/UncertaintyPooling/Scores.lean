import UncertaintyPooling.Defs

namespace UncertaintyPooling

noncomputable section

theorem total_nonneg {R : Type*} [Fintype R] {m : R → ℝ}
    (hm : ∀ j, 0 ≤ m j) : 0 ≤ total m := Finset.sum_nonneg (fun j _ => hm j)

theorem first_le_total {R : Type*} [Fintype R] (m : Moments R) (j : R) :
    m.first j ≤ total m.first :=
  Finset.single_le_sum (fun k _ => m.nonneg k) (Finset.mem_univ j)

theorem two_first_le_total {R : Type*} [Fintype R] [DecidableEq R]
    (m : Moments R) {j k : R} (hjk : j ≠ k) :
    m.first j + m.first k ≤ total m.first := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({j, k} : Finset R) ⊆ Finset.univ by intro a ha; exact Finset.mem_univ a)
    (fun a _ _ => m.nonneg a)
  simpa [total, hjk] using h

theorem folded_valid {R : Type*} [Fintype R] [DecidableEq R]
    (m : Moments R) : ScoreValid (folded m.first) := by
  intro j k hjk
  have h := two_first_le_total m hjk
  unfold folded
  linarith

theorem second_nonneg {R : Type*} [Fintype R] (m : Moments R) : 0 ≤ m.second :=
  le_trans (sq_nonneg _) m.sq_le

theorem total_le_sqrt {R : Type*} [Fintype R] (m : Moments R) :
    total m.first ≤ Real.sqrt m.second := by
  have hq := Real.sq_sqrt (second_nonneg m)
  have hs := Real.sqrt_nonneg m.second
  have hm := total_nonneg m.nonneg
  nlinarith [m.sq_le]

theorem folded_lower {R : Type*} [Fintype R] (m : Moments R) (j : R) :
    -Real.sqrt m.second ≤ folded m.first j := by
  have h := total_le_sqrt m
  have hn := m.nonneg j
  unfold folded
  linarith

/-- The elementary quadratic criterion is proved, not assumed in the summary model. -/
theorem mean_score_minimizes {R : Type*} [DecidableEq R]
    {f : R → ℝ} (valid : ScoreValid f) {j : R} {r : ℝ}
    (hm : MeanScore f j r) (Q : ℝ) :
    ∀ k t, 0 ≤ t → Q + r ^ 2 - 2 * r * f j ≤ Q + t ^ 2 - 2 * t * f k := by
  intro k t ht
  by_cases hr : r = 0
  · have hf := hm.2.1 hr k
    have hp : 0 ≤ -2 * t * f k := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hf]
    subst r
    nlinarith [sq_nonneg t]
  · have hrp : 0 < r := lt_of_le_of_ne hm.1 (Ne.symm hr)
    have hfr := hm.2.2 hrp
    by_cases hkj : k = j
    · subst k
      nlinarith [sq_nonneg (t - r)]
    · have hf := valid j k (Ne.symm hkj)
      have hfk : f k ≤ 0 := by linarith
      have hp := mul_nonpos_of_nonneg_of_nonpos ht hfk
      nlinarith [sq_nonneg t, sq_nonneg r]

/-- Positive optimal radii equal their folded score; an origin optimum has
all folded scores nonpositive. -/
theorem minimizes_mean_score {R : Type*} {f : R → ℝ} {j : R} {r Q : ℝ}
    (hr : 0 ≤ r)
    (hmin : ∀ k t, 0 ≤ t → Q + r ^ 2 - 2 * r * f j ≤ Q + t ^ 2 - 2 * t * f k) :
    MeanScore f j r := by
  refine ⟨hr, ?_, ?_⟩
  · intro hzero k
    by_contra h
    have hp : 0 < f k := by linarith
    have hh := hmin k (f k) (le_of_lt hp)
    subst r
    nlinarith [sq_pos_of_pos hp]
  · intro hp
    by_cases hf : 0 ≤ f j
    · have hh := hmin j (f j) hf
      have hz : (r - f j) ^ 2 = 0 := le_antisymm (by nlinarith [hh]) (sq_nonneg _)
      have heq : r = f j := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
      exact heq.symm
    · have hh := hmin j 0 (le_refl 0)
      have hfn : f j < 0 := lt_of_not_ge hf
      have hprod : r * f j < 0 := mul_neg_of_pos_of_neg hp hfn
      nlinarith [sq_pos_of_pos hp]

theorem mean_iff_risk_minimum {R : Type*} [Fintype R] [DecidableEq R]
    (m : Moments R) (j : R) (r : ℝ) (hr : 0 ≤ r) :
    MeanAt m j r ↔ ∀ k t, 0 ≤ t → risk m j r ≤ risk m k t := by
  constructor
  · intro hm
    exact mean_score_minimizes (folded_valid m) hm m.second
  · intro hm
    exact minimizes_mean_score hr hm

theorem summary_risk_value {R : Type*} [Fintype R]
    {s : Study R} {m : Moments R} (h : Compatible s m) :
    risk m s.ray s.radius = s.variance := by
  by_cases hr : s.radius = 0
  · simp [risk, h.2, hr]
  · have hp : 0 < s.radius := lt_of_le_of_ne s.radius_nonneg (Ne.symm hr)
    have hf := h.1.2.2 hp
    simp only [risk, h.2, hf]
    ring

theorem one_study_score_bounds {R : Type*} [Fintype R] [DecidableEq R]
    {s : Study R} {m : Moments R} (h : Compatible s m) (j : R) :
    lowerScore s j ≤ folded m.first j ∧ folded m.first j ≤ upperScore s j := by
  by_cases active : 0 < s.radius ∧ s.ray = j
  · rcases active with ⟨hr, rfl⟩
    have hf := h.1.2.2 hr
    simp [lowerScore, upperScore, hr, hf]
  · have low := folded_lower m j
    rw [h.2] at low
    have upper : folded m.first j ≤ -s.radius := by
      by_cases hr : s.radius = 0
      · simpa [hr] using h.1.2.1 hr j
      · have hp : 0 < s.radius := lt_of_le_of_ne s.radius_nonneg (Ne.symm hr)
        have hj : s.ray ≠ j := by intro heq; exact active ⟨hp, heq⟩
        have hf := h.1.2.2 hp
        have pair := folded_valid m s.ray j hj
        linarith
    exact ⟨by simpa [lowerScore, active] using low,
      by simpa [upperScore, active] using upper⟩

theorem pool_score_valid {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (m : I → Moments R) :
    ScoreValid (poolScore w m) := by
  intro j k hjk
  unfold poolScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i hi
  have h := mul_nonpos_of_nonneg_of_nonpos (hw i) (folded_valid (m i) j k hjk)
  nlinarith

theorem pooled_risk_formula {I R : Type*} [Fintype I] [Fintype R]
    {w : I → ℝ} (hw : ∑ i, w i = 1) (m : I → Moments R) (j : R) (r : ℝ) :
    pooledRisk w m j r = (∑ i, w i * (m i).second) + r ^ 2 - 2 * r * poolScore w m j := by
  unfold pooledRisk risk poolScore
  calc
    _ = ∑ i, (w i * (m i).second + w i * r ^ 2 -
        2 * r * (w i * folded (m i).first j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, w i * (m i).second) + (∑ i, w i) * r ^ 2 -
        2 * r * (∑ i, w i * folded (m i).first j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [hw]; ring

theorem pooled_score_bounds {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : I → Study R}
    {m : I → Moments R} (hc : ∀ i, Compatible (s i) (m i)) (j : R) :
    lowerPool w s j ≤ poolScore w m j ∧ poolScore w m j ≤ upperPool w s j := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (one_study_score_bounds (hc i) j).1 (hw i)
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (one_study_score_bounds (hc i) j).2 (hw i)

end

end UncertaintyPooling
