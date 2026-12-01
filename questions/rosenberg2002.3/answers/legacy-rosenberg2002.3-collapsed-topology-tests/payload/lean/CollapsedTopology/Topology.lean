import CollapsedTopology.Inverse

namespace CollapsedTopology

theorem exchange_involutive (p : Law) : exchangeBC (exchangeBC p) = p := by
  cases p
  rfl

theorem exchange_positive {p : Law} (h : PositiveLaw p) : PositiveLaw (exchangeBC p) := by
  rcases h with ⟨ha, hb, hc, hs⟩
  exact ⟨hb, ha, hc, by dsimp [exchangeBC]; linarith⟩

theorem outgroup_range {x y : ℝ} (h : Interior x y) :
    0 < outgroupCoord x y ∧ outgroupCoord x y < 7 := by
  rcases h with ⟨hx, hx1, hy, hy1⟩
  have hy2 : y ^ 2 < 1 := by nlinarith [mul_pos hy (sub_pos.mpr hy1)]
  have hxy : x * y ^ 2 < 1 := by
    have := mul_lt_mul_of_pos_left hy2 hx
    nlinarith
  dsimp [outgroupCoord]
  constructor
  · positivity
  · linarith

theorem outgroup_positive {x y : ℝ} (h : Interior x y) : PositiveLaw (outgroupA x y) := by
  obtain ⟨hw, hw7⟩ := outgroup_range h
  dsimp [PositiveLaw, outgroupA]
  refine ⟨by positivity, by positivity, by linarith, by ring⟩

theorem sister_positive {x y : ℝ} (h : Interior x y) : PositiveLaw (sister x y) := by
  have hb := interior_image_bounds h
  have ho := strict_modal_order h
  have hc : 0 < (sister x y).bc := by
    rw [law_from_coordinates]
    dsimp [uvLaw]
    exact add_pos (div_pos hb.1 (by norm_num)) (div_pos hb.2.1 (by norm_num))
  have hl := sister_isLaw ⟨h.1, le_of_lt h.2.1, h.2.2.1, le_of_lt h.2.2.2⟩
  exact ⟨lt_trans (lt_trans hc ho.1) ho.2, lt_trans hc ho.1, hc, hl.2.2.2⟩

theorem outgroup_relabeling (x y : ℝ) :
    outgroupA x y = ⟨(rawOutgroup x y).ac, (rawOutgroup x y).bc,
      (rawOutgroup x y).ab⟩ := by
  rw [first_event_outgroup_law]
  ext <;> dsimp [outgroupA, outgroupCoord, outgroup] <;> ring

theorem topology_contrasts {x y : ℝ} (h : Interior x y) :
    0 < contrast (sister x y) ∧ contrast (exchangeBC (sister x y)) < 0 ∧
      contrast (outgroupA x y) = 0 := by
  have ho := (strict_modal_order h).2
  dsimp [contrast, exchangeBC, outgroupA]
  exact ⟨sub_pos.mpr ho, sub_neg.mpr ho, sub_self _⟩

theorem boundary_alias (x y : ℝ) :
    sister (outgroupCoord x y - 6) 1 = outgroupA x y ∧
    exchangeBC (sister (outgroupCoord x y - 6) 1) = outgroupA x y := by
  constructor <;> ext <;> dsimp [exchangeBC, sister, outgroupA, outgroupCoord] <;> ring

theorem star_coordinates (x y : ℝ) :
    uCoord (outgroupA x y) = 8 - outgroupCoord x y ∧
    vCoord (outgroupA x y) = outgroupCoord x y - 6 := by
  constructor <;> dsimp [uCoord, vCoord, outgroupA] <;> ring

theorem star_cubic_margin (s : ℝ) :
    (2 - s) ^ 3 - s = (1 - s) * ((1 - s) ^ 2 + 3 * (1 - s) + 4) := by
  ring

theorem true_outgroup_in_zone {x y : ℝ} (h : Interior x y)
    (hw : 6 < outgroupCoord x y) : NearStar (outgroupA x y) := by
  have hw7 := (outgroup_range h).2
  have he : exchangeBC (outgroupA x y) = outgroupA x y := rfl
  have hm : outgroupCoord x y - 6 < (8 - outgroupCoord x y) ^ 3 := by
    have hs : 0 < 1 - (outgroupCoord x y - 6) := by linarith
    have hp : 0 < (1 - (outgroupCoord x y - 6)) *
        ((1 - (outgroupCoord x y - 6)) ^ 2 +
          3 * (1 - (outgroupCoord x y - 6)) + 4) := by positivity
    nlinarith [star_cubic_margin (outgroupCoord x y - 6)]
  have hu := (star_coordinates x y).1
  have hv := (star_coordinates x y).2
  refine ⟨outgroup_positive h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]; linarith
  · rw [hv]; linarith
  · rwa [hu, hv]
  · rw [he, hu]; linarith
  · rw [he, hv]; linarith
  · rwa [he, hu, hv]

theorem normalized_uv_sum (p : Law) (h : p.ab + p.ac + p.bc = 1) :
    uCoord p + vCoord p = 2 - 2 * contrast p := by
  dsimp [uCoord, vCoord, contrast]
  linarith

theorem positive_contrast_realized {q : Law} (h : NearStar q)
    (hd : 0 < contrast q) : ∃ x y : ℝ, Interior x y ∧ sister x y = q := by
  have hs : uCoord q + vCoord q < 2 := by
    rw [normalized_uv_sum q h.1.2.2.2]
    linarith
  obtain ⟨x, y, hi, hu, hv⟩ := strict_feasible_iff.mp
    (show StrictFeasible (uCoord q) (vCoord q) from ⟨h.2.1, h.2.2.1, h.2.2.2.1, hs⟩)
  refine ⟨x, y, hi, ?_⟩
  rw [law_from_coordinates, hu, hv]
  exact reconstruct_normalized_law h.1.2.2.2

theorem exchange_zone {q : Law} (h : NearStar q) : NearStar (exchangeBC q) := by
  rcases h with ⟨hp, hu, hv, hc, hu', hv', hc'⟩
  refine ⟨exchange_positive hp, hu', hv', hc', ?_, ?_, ?_⟩
  · simpa only [exchange_involutive] using hu
  · simpa only [exchange_involutive] using hv
  · simpa only [exchange_involutive] using hc

theorem negative_contrast_realized {q : Law} (h : NearStar q)
    (hd : contrast q < 0) :
    ∃ x y : ℝ, Interior x y ∧ exchangeBC (sister x y) = q := by
  have hd' : 0 < contrast (exchangeBC q) := by dsimp [contrast, exchangeBC] at *; linarith
  obtain ⟨x, y, hi, he⟩ := positive_contrast_realized (exchange_zone h) hd'
  refine ⟨x, y, hi, ?_⟩
  rw [he, exchange_involutive]

theorem explicit_true_point :
    Interior (320 / 361 : ℝ) (19 / 20) ∧
    6 < outgroupCoord (320 / 361) (19 / 20) ∧
    outgroupCoord (320 / 361) (19 / 20) = 13 / 2 := by
  norm_num [Interior, outgroupCoord]

theorem explicit_empirical_point :
    NearStar (⟨11 / 30, 16 / 45, 5 / 18⟩ : Law) ∧
    contrast (⟨11 / 30, 16 / 45, 5 / 18⟩ : Law) = 1 / 90 := by
  norm_num [NearStar, PositiveLaw, contrast, exchangeBC, uCoord, vCoord]

end CollapsedTopology
