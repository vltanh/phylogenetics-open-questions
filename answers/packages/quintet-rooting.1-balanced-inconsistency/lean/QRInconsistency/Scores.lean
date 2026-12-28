import QRInconsistency.Defs

namespace QRInconsistency

open scoped BigOperators Topology

theorem positivePart_identity (x : ℝ) :
    2 * positivePart x = x + |x| := by
  by_cases hx : 0 ≤ x
  · simp only [positivePart, max_eq_right hx, abs_of_nonneg hx]
    ring
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [positivePart, max_eq_left hx', abs_of_nonpos hx']

theorem cross_ge_within (a b c d : ℝ) : within a b c d ≤ cross a b c d := by
  have h1 := abs_add_le (a - c) (c - b)
  have h2 := abs_add_le (a - d) (d - b)
  have h3 := abs_add_le (c - a) (a - d)
  have h4 := abs_add_le (c - b) (b - d)
  have e1 : a - c + (c - b) = a - b := by ring
  have e2 : a - d + (d - b) = a - b := by ring
  have e3 : c - a + (a - d) = c - d := by ring
  have e4 : c - b + (b - d) = c - d := by ring
  rw [e1, abs_sub_comm c b] at h1
  rw [e2, abs_sub_comm d b] at h2
  rw [e3, abs_sub_comm c a] at h3
  rw [e4, abs_sub_comm c b] at h4
  unfold within cross
  linarith

theorem gap_plus (common weight u v a b c d : ℝ) :
    caterpillarPlus common weight u v a b c d -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d + contrast u v a b c d / 2 := by
  have h0 := positivePart_identity (u - v)
  have h1 := positivePart_identity (a - c)
  have h2 := positivePart_identity (a - d)
  have h3 := positivePart_identity (b - c)
  have h4 := positivePart_identity (b - d)
  unfold caterpillarPlus balancedLocal offset contrast within cross
  linear_combination h0 / 2 + h1 / 4 + h2 / 4 + h3 / 4 + h4 / 4

theorem gap_minus (common weight u v a b c d : ℝ) :
    caterpillarMinus common weight u v a b c d -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d - contrast u v a b c d / 2 := by
  have h0 := positivePart_identity (v - u)
  have h1 := positivePart_identity (c - a)
  have h2 := positivePart_identity (c - b)
  have h3 := positivePart_identity (d - a)
  have h4 := positivePart_identity (d - b)
  rw [abs_sub_comm v u] at h0
  rw [abs_sub_comm c a] at h1
  rw [abs_sub_comm c b] at h2
  rw [abs_sub_comm d a] at h3
  rw [abs_sub_comm d b] at h4
  unfold caterpillarMinus balancedLocal offset contrast within cross
  linear_combination h0 / 2 + h1 / 4 + h2 / 4 + h3 / 4 + h4 / 4

theorem min_symmetric (b z : ℝ) : min (b + z) (b - z) = b - |z| := by
  by_cases hz : 0 ≤ z
  · rw [min_eq_right (by linarith), abs_of_nonneg hz]
  · have hz' : z ≤ 0 := le_of_not_ge hz
    rw [min_eq_left (by linarith), abs_of_nonpos hz']
    ring

theorem minimum_gap (common weight u v a b c d : ℝ) :
    min (caterpillarPlus common weight u v a b c d)
        (caterpillarMinus common weight u v a b c d) -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d - |contrast u v a b c d| / 2 := by
  have hp := gap_plus common weight u v a b c d
  have hm := gap_minus common weight u v a b c d
  have hp' : caterpillarPlus common weight u v a b c d =
      (balancedLocal common weight u v a b c d + offset weight u v a b c d) +
        contrast u v a b c d / 2 := by linarith
  have hm' : caterpillarMinus common weight u v a b c d =
      (balancedLocal common weight u v a b c d + offset weight u v a b c d) -
        contrast u v a b c d / 2 := by linarith
  rw [hp', hm', min_symmetric]
  norm_num [abs_div] <;> ring

theorem cone_iff_wrong (common u v a b c d : ℝ) :
    cone u v a b c d ↔
      caterpillarPlus common 1 u v a b c d < balancedLocal common 1 u v a b c d ∨
      caterpillarMinus common 1 u v a b c d < balancedLocal common 1 u v a b c d := by
  have hg : min (caterpillarPlus common 1 u v a b c d)
      (caterpillarMinus common 1 u v a b c d) - balancedLocal common 1 u v a b c d =
      within a b c d / 4 - |contrast u v a b c d| / 2 := by
    simpa [offset] using minimum_gap common 1 u v a b c d
  constructor
  · intro hc
    by_contra h
    push_neg at h
    have hb := le_min h.1 h.2
    unfold cone at hc
    linarith
  · intro h
    unfold cone
    rcases h with hp | hm
    · have hl := min_le_left (caterpillarPlus common 1 u v a b c d)
        (caterpillarMinus common 1 u v a b c d)
      linarith
    · have hl := min_le_right (caterpillarPlus common 1 u v a b c d)
        (caterpillarMinus common 1 u v a b c d)
      linarith

theorem offset_le_original (weight u v a b c d : ℝ) (hw : 1 ≤ weight) :
    offset weight u v a b c d ≤ within a b c d / 4 := by
  have hc := cross_ge_within a b c d
  have ha := abs_nonneg (u - v)
  have hprod := mul_nonneg (sub_nonneg.mpr hw)
    (show 0 ≤ cross a b c d - within a b c d + 2 * |u - v| by linarith)
  unfold offset
  nlinarith

theorem weighted_cone_wrong (common weight u v a b c d : ℝ)
    (hw : 1 ≤ weight) (hc : cone u v a b c d) :
    caterpillarPlus common weight u v a b c d < balancedLocal common weight u v a b c d ∨
    caterpillarMinus common weight u v a b c d < balancedLocal common weight u v a b c d := by
  have hg := minimum_gap common weight u v a b c d
  have ho := offset_le_original weight u v a b c d hw
  by_contra h
  push_neg at h
  have hb := le_min h.1 h.2
  unfold cone at hc
  linarith

theorem betweenPenalty_eq_zero (f : QuintetVector) (s t : Finset (Fin 15))
    (hf : ValidOrder f)
    (hst : ∀ i ∈ s, ∀ j ∈ t, level j < level i) : betweenPenalty f s t = 0 := by
  have hz : (∑ i ∈ s, ∑ j ∈ t, positivePart (f j - f i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    exact max_eq_left (sub_nonpos.mpr (hf i j (hst i hi j hj)))
  simp [betweenPenalty, hz]

theorem ordinary_zero (f : QuintetVector) (hf : ValidOrder f) :
    balancedOrdinary f = 0 ∧ plusOrdinary f = 0 ∧ minusOrdinary f = 0 := by
  have z1 := betweenPenalty_eq_zero f leading second hf (by decide)
  have z2 := betweenPenalty_eq_zero f leading side hf (by decide)
  have z3 := betweenPenalty_eq_zero f second middle hf (by decide)
  have z4 := betweenPenalty_eq_zero f side middle hf (by decide)
  have z5 := betweenPenalty_eq_zero f middle rare hf (by decide)
  have z6 := betweenPenalty_eq_zero f leading {1} hf (by decide)
  have z7 := betweenPenalty_eq_zero f leading {2} hf (by decide)
  have z8 := betweenPenalty_eq_zero f {1} plusPair hf (by decide)
  have z9 := betweenPenalty_eq_zero f side plusPair hf (by decide)
  have z10 := betweenPenalty_eq_zero f plusPair rare hf (by decide)
  have z11 := betweenPenalty_eq_zero f {2} minusPair hf (by decide)
  have z12 := betweenPenalty_eq_zero f side minusPair hf (by decide)
  have z13 := betweenPenalty_eq_zero f minusPair rare hf (by decide)
  simp [balancedOrdinary, plusOrdinary, minusOrdinary,
    z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13]

theorem full_score_wrong (f : QuintetVector) (hf : ValidOrder f) :
    cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) ↔
      plusScore f 1 < balancedScore f 1 ∨ minusScore f 1 < balancedScore f 1 := by
  have hz := ordinary_zero f hf
  simpa [balancedScore, plusScore, minusScore, hz.1, hz.2.1, hz.2.2] using
    cone_iff_wrong (commonInvariant f) (f 1) (f 2) (f 4) (f 11) (f 5) (f 8)

theorem full_weighted_wrong (f : QuintetVector) (weight : ℝ)
    (hf : ValidOrder f) (hw : 1 ≤ weight)
    (hc : cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8)) :
    plusScore f weight < balancedScore f weight ∨
      minusScore f weight < balancedScore f weight := by
  have hz := ordinary_zero f hf
  simpa [balancedScore, plusScore, minusScore, hz.1, hz.2.1, hz.2.2] using
    weighted_cone_wrong (weight * commonInvariant f) weight
      (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) hw hc

end QRInconsistency
