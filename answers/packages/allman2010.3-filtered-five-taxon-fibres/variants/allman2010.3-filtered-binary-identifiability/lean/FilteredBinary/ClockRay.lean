module

public import FilteredBinary.ClockUnique

@[expose] public section

namespace FilteredBinary

lemma symmetric_data (q : Coordinates) (hq : Admissible q) (hc : FlatClock q) :
    1 < s q ∧ r q = s q ∧ h q = 0 ∧ (∀ z, fiberY q z = z) ∧ 1 < t q := by
  have hs := (clock_origin q hq .middle hc.1).2.1
  have hxy := hc.2
  have hac : q.A = q.C := hc.1.2.2.1
  have hrs : r q = s q := by
    simp only [r, s, leftMiddleWeight, rightMiddleWeight, hxy, hac]
  have hh : h q = 0 := by
    rw [h_relation q hq, hrs]
    simp only [X,Y,hxy,sub_self]
  have hw (z : ℝ) : fiberY q z = z := by
    unfold fiberY
    rw [hh, zero_add, hrs, mul_div_cancel_left₀ _ (by linarith : s q ≠ 0)]
  refine ⟨hs,hrs,hh,hw,?_⟩
  have hx := X_gt_one q hq
  have ha := (fiber_admissible_iff q hq _ hx (by rw [hw]; exact hx)).mp
    (by rw [fiber_at_X q hq]; exact hq)
  rw [hw, hrs, hh] at ha
  have ht : 0 < (t q - 1) * (X q - s q) := by linarith only [ha.2.2.2.1]
  exact sub_pos.mp (pos_of_mul_pos_left ht (sub_pos.mpr ha.1).le)

theorem clock_ray (q : Coordinates) (hq : Admissible q) (hc : FlatClock q) (z : ℝ) :
    (1 < z ∧ 1 < fiberY q z ∧ Admissible (fiber q z) ∧ Clock (fiber q z) .middle) ↔
    clockBound q < z := by
  obtain ⟨hs,hrs,hh,hw,ht⟩ := symmetric_data q hq hc
  rw [clockBound, max_lt_iff, div_lt_iff₀ (sub_pos.mpr hs)]
  constructor
  · rintro ⟨hz, hy, ha, hm⟩
    have hzs := ((fiber_admissible_iff q hq z hz hy).mp ha).1
    have hg : leftGap q z < 0 := ((clock_test q hq z hz hy .middle).mp hm).2.2.2
    rw [leftGap, hh, hrs] at hg
    exact ⟨hzs, by linarith only [hg]⟩
  · rintro ⟨hzs,hb⟩
    have hz := hs.trans hzs
    have hy : 1 < fiberY q z := by rw [hw]; exact hz
    refine ⟨hz, hy, (fiber_admissible_iff q hq z hz hy).mpr ?_,
      (clock_test q hq z hz hy .middle).mpr ?_⟩
    · rw [hw, hrs, hh]
      have hz' := sub_pos.mpr hzs
      have hf := mul_pos (sub_pos.mpr ht) hz'
      have hl := mul_pos (by linarith only [hs] : 0 < s q + 1) hz'
      exact ⟨hzs,hzs,by linarith only [hl,hb],by linarith only [hf],by linarith only [hf]⟩
    · change 1 < r q ∧ 1 < s q ∧ leftGap q z = rightGap q z ∧ leftGap q z < 0
      rw [leftGap, rightGap, hw, hh, hrs, add_zero, sub_zero]
      exact ⟨hs, hs, rfl, by linarith only [hb]⟩

theorem clock_ray_realization (e : Edges) (he : ValidEdges e) (hc : FlatClock (coordinates e))
    (z : ℝ) (hz : clockBound (coordinates e) < z) :
    ValidEdges (realize (fiber (coordinates e) z)) ∧
    FlatClock (coordinates (realize (fiber (coordinates e) z))) ∧
    observation (realize (fiber (coordinates e) z)) = observation e ∧
    X (coordinates (realize (fiber (coordinates e) z))) = z := by
  have hq := coordinates_admissible e he
  obtain ⟨hx, hw, ha, hm⟩ := (clock_ray _ hq hc z).2 hz
  rw [coordinates_realize _ ha]
  have hy := (symmetric_data _ hq hc).2.2.2.1 z
  refine ⟨realize_valid _ ha, ⟨hm, ?_⟩, ?_, ?_⟩
  · simp only [fiber,chart,hy]
  · funext i
    rw [observation_formula, coordinates_realize _ ha, observation_fiber _ hq z hx hw,
      observation_formula]
  · have hp : z + 1 ≠ 0 := by linarith
    dsimp [X, fiber, chart]
    field_simp
    ring

end FilteredBinary
