module

public import MDCAnomaly.Axis
public import MDCAnomaly.Regions

@[expose] public section
namespace MDCAnomaly

private theorem stem_drop (x y : ℝ) (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    adjacent x y v < adjacent x y u ∧ remote x y v < remote x y u := by
  have hxy := mul_le_of_le_one_left hy.le hx'.le
  have h3 := sub_nonneg.mpr (pow_le_pow_left₀ hu huv.le 3)
  have h6 := sub_nonneg.mpr (pow_le_pow_left₀ hu huv.le 6)
  have h6' := mul_nonneg h6 (show 0 ≤ 19*x*y by positivity)
  constructor
  · have h1 := mul_pos (sub_pos.mpr huv)
      (show 0 < 540 + 90*y + 270*x - 108*x*y by
        linarith [mul_le_of_le_one_right hx.le hy1.le])
    have h3' := mul_nonneg h3 (show 0 ≤ 120*y + 90*x + 20*x*y by positivity)
    unfold adjacent
    linarith only [h1, h3', h6']
  · have h1 := mul_pos (sub_pos.mpr huv)
      (show 0 < 360 + 270*y + 180*x - 108*x*y by linarith)
    have h3' := mul_nonneg h3 (show 0 ≤ 120*y + 30*x - 40*x*y by linarith)
    unfold remote
    linarith only [h1, h3', h6']

private theorem zero_threshold (f : ℝ → ℝ) (hc : Continuous f)
    (hd : ∀ u v, 0 ≤ u → u < v → f v < f u) (hp : 0 < f 0) (hn : f 1 < 0) :
    ∃ t, 0 < t ∧ t < 1 ∧ f t = 0 ∧
      ∀ z, 0 ≤ z → (0 ≤ f z ↔ z ≤ t) ∧ (0 < f z ↔ z < t) := by
  obtain ⟨t, ⟨ht, hl⟩, e⟩ :=
    intermediate_value_Icc' zero_le_one hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hn.le, hp.le⟩)
  have ht0 := lt_of_le_of_ne ht (by rintro rfl; exact hp.ne' e)
  have ht1 := lt_of_le_of_ne hl (by rintro rfl; exact hn.ne e)
  refine ⟨t, ht0, ht1, e, ?_⟩
  intro z hz
  rcases lt_trichotomy z t with h | rfl | h
  · have h' := hd z t hz h
    rw [e] at h'
    exact ⟨iff_of_true h'.le h.le, iff_of_true h' h⟩
  · simp [e]
  · have h' := hd t z ht h
    rw [e] at h'
    exact ⟨iff_of_false h'.not_ge h.not_ge, iff_of_false h'.not_gt h.not_gt⟩

theorem stem_thresholds (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧
      min (adjacent x y a) (remote x y a) = 0 ∧ adjacent x y b = 0 ∧
      (a < b ↔ remote x y b < 0) ∧
      ∀ z, 0 < z → z < 1 →
        (survives false (fiveParams x y z) reference ↔ z ≤ a) ∧
        (survives true (fiveParams x y z) reference ↔ z < a) ∧
        (locallyStrict x y z ↔ z < b) := by
  have hy0 := hx.trans_le hxy
  have hx1 := hxy.trans_lt hy
  have hp : 0 < adjacent x y 0 := by
    unfold adjacent
    linarith [mul_pos hx hy0]
  have hr : 0 < remote x y 0 := by
    unfold remote
    linarith [mul_le_of_le_one_left hy0.le hx1.le]
  have hn : adjacent x y 1 < 0 := by
    unfold adjacent
    linarith [mul_le_of_le_one_left hy0.le hx1.le]
  have hc : Continuous (adjacent x y) := by unfold adjacent; fun_prop
  have hd : Continuous (remote x y) := by unfold remote; fun_prop
  have drop := stem_drop x y hx hx1 hy0 hy
  obtain ⟨a, ha0, ha1, fa, ha⟩ := zero_threshold _ (hc.min hd)
    (fun u v hu huv => min_lt_min (drop u v hu huv).1 (drop u v hu huv).2)
    (lt_min hp hr) (lt_of_le_of_lt (min_le_left _ _) hn)
  obtain ⟨b, hb0, hb1, fb, hb⟩ := zero_threshold _ hc
    (fun u v hu huv => (drop u v hu huv).1) hp hn
  have hab : a ≤ b := (hb a ha0.le).1.mp (fa.ge.trans (min_le_left _ _))
  have hba : b ≤ a ↔ 0 ≤ remote x y b := by
    rw [← (ha b hb0.le).1]
    simp [fb]
  refine ⟨a, b, ha0, hab, hb1, fa, fb, lt_iff_lt_of_le_iff_le hba, ?_⟩
  intro z hz hz1
  have hh : interior x y z := ⟨hx, hx1, hy0, hy, hz, hz1⟩
  rw [five_optimum x y z hh, five_uniqueness x y z hh, five_local x y z hh,
    (closest_ordered x y z hh hxy).1, (closest_ordered x y z hh hxy).2]
  exact ⟨(ha z hz.le).1, (ha z hz.le).2, (hb z hz.le).2⟩

private theorem cherry_gain (x u v z : ℝ) (hxu : x < u)
    (hv : 0 < v) (hv' : v < 1) (hz : 0 < z) (hz' : z < 1) :
    adjacent x v z < adjacent u v z ∧ remote x v z < remote u v z := by
  have h3 : z^3 ≤ 1 := pow_le_one₀ hz.le hz'.le
  have h6 : z^6 ≤ z^3 := pow_le_pow_of_le_one hz.le hz'.le (by decide)
  constructor
  · have h : 0 < 360-270*z-90*z^3 + v*(60+108*z-20*z^3-19*z^6) := by
      linarith [mul_pos hv (show 0 < 60+108*z-20*z^3-19*z^6 by linarith)]
    unfold adjacent
    linarith only [mul_pos (sub_pos.mpr hxu) h]
  · have h : 0 < 360-180*z-30*z^3 + v*(-150+108*z+40*z^3-19*z^6) := by
      have hh : 0 < 108*z+40*z^3-19*z^6 := by linarith [pow_pos hz 3]
      linarith [mul_pos hv hh]
    unfold remote
    linarith only [mul_pos (sub_pos.mpr hxu) h]

private theorem cherry_shrink (x y v z : ℝ) (hx : 0 < x)
    (hv : 0 < v) (hvy : v < y) (hz : 0 < z) (hz' : z < 1)
    (ha : 0 ≤ adjacent x y z) (hr : 0 ≤ remote x y z) :
    0 < adjacent x v z ∧ 0 < remote x v z := by
  have h3 : z^3 ≤ 1 := pow_le_one₀ hz.le hz'.le
  have hy := hv.trans hvy
  constructor
  · have h : 0 < adjacent x 0 z := by
      unfold adjacent
      linarith [mul_pos hx (show 0 < 360-270*z-90*z^3 by linarith)]
    apply (mul_pos_iff_of_pos_left hy).mp
    have e : y*adjacent x v z = (y-v)*adjacent x 0 z + v*adjacent x y z := by
      unfold adjacent
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hvy) h) (mul_nonneg hv.le ha)
  · have h : 0 < remote x 0 z := by
      unfold remote
      linarith [mul_pos hx (show 0 < 360-180*z-30*z^3 by linarith)]
    apply (mul_pos_iff_of_pos_left hy).mp
    have e : y*remote x v z = (y-v)*remote x 0 z + v*remote x y z := by
      unfold remote
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hvy) h) (mul_nonneg hv.le hr)

theorem inward_cherries (x y z u v : ℝ) (h : interior x y z)
    (hx : x ≤ u) (hu : u ≤ v) (hv : v ≤ y) (hs : x < u ∨ v < y)
    (ho : survives false (fiveParams x y z) reference) :
    survives true (fiveParams u v z) reference := by
  have hxy := (hx.trans hu).trans hv
  obtain ⟨ha, hr⟩ : 0 ≤ adjacent x y z ∧ 0 ≤ remote x y z := by
    rwa [five_optimum x y z h, (closest_ordered x y z h hxy).1, le_min_iff] at ho
  obtain ⟨hx0, _, _, hy1, hz, hz'⟩ := h
  have hu0 := hx0.trans_le hx
  have hv0 := hu0.trans_le hu
  have hv1 := hv.trans_lt hy1
  have hh : interior u v z := ⟨hu0, hu.trans_lt hv1, hv0, hv1, hz, hz'⟩
  rw [five_uniqueness _ _ _ hh, (closest_ordered _ _ _ hh hu).1, lt_min_iff]
  rcases hv.eq_or_lt with rfl | hlt
  · obtain ⟨ha', hr'⟩ := cherry_gain _ _ _ _ (hs.resolve_right (lt_irrefl _)) hv0 hv1 hz hz'
    exact ⟨ha.trans_lt ha', hr.trans_lt hr'⟩
  · have hc := cherry_shrink _ _ _ _ hx0 hv0 hlt hz hz' ha hr
    rcases hx.eq_or_lt with rfl | hlt'
    · exact hc
    obtain ⟨ha', hr'⟩ := cherry_gain _ _ _ _ hlt' hv0 hv1 hz hz'
    exact ⟨hc.1.trans ha', hc.2.trans hr'⟩

theorem sharp_slice (y : ℝ) (hy : 7/10 ≤ y) (hy' : y < 1) :
    locallyStrict (7/10) y (9/10) ∧
      (survives false (fiveParams (7/10) y (9/10)) reference ↔
        y ≤ 2930970000/2980320551) ∧
      (survives true (fiveParams (7/10) y (9/10)) reference ↔
        y < 2930970000/2980320551) := by
  have h : interior (7/10) y (9/10) := by unfold interior; refine ⟨?_, ?_, ?_, hy', ?_, ?_⟩ <;> linarith
  have hj : 0 < adjacent (7/10) y (9/10) := by unfold adjacent; linarith
  rw [five_local _ _ _ h, five_optimum _ _ _ h, five_uniqueness _ _ _ h,
    (closest_ordered _ _ _ h hy).1, (closest_ordered _ _ _ h hy).2, le_min_iff, lt_min_iff]
  simp only [hj, hj.le, true_and]
  unfold remote
  constructor <;> constructor <;> intro h' <;> linarith

end MDCAnomaly
