import CollapsedTopology.Topology

namespace CollapsedTopology

theorem log_tangent_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b - a := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hb ha)) (le_of_lt ha)
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at h
  have he : a * (b / a - 1) = b - a := by field_simp [ne_of_gt ha] <;> ring
  rwa [he] at h

theorem log_tangent_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a * (Real.log b - Real.log a) < b - a := by
  have hr : b / a ≠ 1 := by
    intro he
    have := (div_eq_one_iff_eq (ne_of_gt ha)).mp he
    exact hne this.symm
  have h := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hb ha) hr) ha
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at h
  have he : a * (b / a - 1) = b - a := by field_simp [ne_of_gt ha] <;> ring
  rwa [he] at h

theorem saturated_score_max {q p : Law} (hq : PositiveLaw q) (hp : PositiveLaw p) :
    score q p ≤ score q q := by
  have ha := log_tangent_le hq.1 hp.1
  have hb := log_tangent_le hq.2.1 hp.2.1
  have hc := log_tangent_le hq.2.2.1 hp.2.2.1
  dsimp [score]
  nlinarith [hq.2.2.2, hp.2.2.2]

theorem pooled_positive {q : Law} (hq : PositiveLaw q) : PositiveLaw (pooled q) := by
  rcases hq with ⟨ha, hb, hc, hs⟩
  refine ⟨by dsimp [pooled]; positivity, by dsimp [pooled]; positivity, hc, ?_⟩
  dsimp [pooled]
  linarith

theorem pooled_score_identity (q p : Law) (hp : p.ab = p.ac) :
    score q p = score (pooled q) p := by
  dsimp [score, pooled]
  rw [hp]
  ring

theorem equality_model_bound {q p : Law} (hq : PositiveLaw q) (hp : PositiveLaw p)
    (he : p.ab = p.ac) : score q p ≤ score q (pooled q) := by
  rw [pooled_score_identity q p he,
    pooled_score_identity q (pooled q) (by rfl)]
  exact saturated_score_max (pooled_positive hq) hp

theorem pooling_strict_loss {q : Law} (hq : PositiveLaw q) (hd : contrast q ≠ 0) :
    score q (pooled q) < score q q := by
  have hp := pooled_positive hq
  have hne : q.ab ≠ (pooled q).ab := by
    intro he
    apply hd
    dsimp [pooled] at he
    dsimp [contrast]
    linarith
  have ha := log_tangent_lt hq.1 hp.1 hne
  have hb := log_tangent_le hq.2.1 hp.2.1
  have hc := log_tangent_le hq.2.2.1 hp.2.2.1
  dsimp [score]
  nlinarith [hq.2.2.2, hp.2.2.2]

theorem finite_ml_failure_ab {q : Law} (hq : NearStar q) (hd : 0 < contrast q) :
    ∃ x y : ℝ, Interior x y ∧ sister x y = q ∧
      score q (pooled q) < score q (sister x y) ∧
      ∀ a b : ℝ, Interior a b → score q (outgroupA a b) ≤ score q (pooled q) := by
  obtain ⟨x, y, hi, he⟩ := positive_contrast_realized hq hd
  refine ⟨x, y, hi, he, ?_, ?_⟩
  · rw [he]
    exact pooling_strict_loss hq.1 (ne_of_gt hd)
  · intro a b hab
    exact equality_model_bound hq.1 (outgroup_positive hab) rfl

theorem finite_ml_failure_ac {q : Law} (hq : NearStar q) (hd : contrast q < 0) :
    ∃ x y : ℝ, Interior x y ∧ exchangeBC (sister x y) = q ∧
      score q (pooled q) < score q (exchangeBC (sister x y)) ∧
      ∀ a b : ℝ, Interior a b → score q (outgroupA a b) ≤ score q (pooled q) := by
  obtain ⟨x, y, hi, he⟩ := negative_contrast_realized hq hd
  refine ⟨x, y, hi, he, ?_, ?_⟩
  · rw [he]
    exact pooling_strict_loss hq.1 (ne_of_lt hd)
  · intro a b hab
    exact equality_model_bound hq.1 (outgroup_positive hab) rfl

end CollapsedTopology
