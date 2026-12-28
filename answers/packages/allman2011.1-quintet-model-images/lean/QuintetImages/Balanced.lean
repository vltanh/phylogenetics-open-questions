import QuintetImages.Codec

noncomputable section
namespace QuintetImages

lemma b_param_closed {x y z : ℝ} (hx : ClosedUnit x) (hy : ClosedUnit y) (hz : ClosedUnit z) :
    BClosed (bParam x y z) := by
  have hr := unit_mul hy hz
  have hry : y*z ≤ y := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hz.2)]
  have hsq : (y*z)^2 ≤ y^2 := pow_le_pow_left₀ hr.1 hry 2
  have hm : 0 ≤ x*(y*z) := mul_nonneg hx.1 hr.1
  have hlow := mul_le_mul_of_nonneg_left hsq hm
  have hupp := mul_le_mul_of_nonneg_left (unit_sq hy) hm
  refine ⟨hx, hr, ?_, ?_, ?_⟩
  · dsimp [bParam]; ring
  · dsimp [bParam]; nlinarith [hlow]
  · dsimp [bParam]; nlinarith [hupp]

lemma b_param_finite {x y z : ℝ} (hx : PosUnit x) (hy : PosUnit y) (hz : PosUnit z) :
    BFinite (bParam x y z) := by
  obtain ⟨_, hr, hm, hn, hN⟩ := b_param_closed (posUnit_unit hx)
    (posUnit_unit hy) (posUnit_unit hz)
  exact ⟨hx, ⟨mul_pos hy.1 hz.1, hr.2⟩, hm, hn, hN⟩

lemma b_param_open {x y z : ℝ} (hx : OpenUnit x) (hy : OpenUnit y) (hz : OpenUnit z) :
    BOpen (bParam x y z) := by
  have hr : OpenUnit (y*z) := by
    refine ⟨mul_pos hy.1 hz.1, ?_⟩
    calc
      y*z < y*1 := mul_lt_mul_of_pos_left hz.2 hy.1
      _ = y := by ring
      _ < 1 := hy.2
  have hys : 0 < 1-y^2 := by
    nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0 < 1+y by linarith [hy.1])]
  have hzs : 0 < 1-z^2 := by
    nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1+z by linarith [hz.1])]
  refine ⟨hx, hr, ?_, ?_, ?_⟩
  · dsimp [bParam]; ring
  · change x*(y*z)^3 < x*y^3*z
    apply sub_pos.mp
    have h := mul_pos (mul_pos (mul_pos hx.1 (pow_pos hy.1 3)) hz.1) hzs
    convert h using 1 <;> ring
  · change x*y^3*z < x*(y*z)
    apply sub_pos.mp
    have h := mul_pos (mul_pos hx.1 hr.1) hys
    convert h using 1 <;> ring

/-- Constructive recovery on the entire stratum x*r>0, including finite
zero-length boundaries. No inverse or existence assumption is supplied. -/
theorem balanced_reconstruction (d : BData) (h : BClosed d)
    (hx : 0 < d.x) (hr : 0 < d.r) :
    PosUnit (bRoot d) ∧ PosUnit (d.r / bRoot d) ∧
      d = bParam d.x (bRoot d) (d.r / bRoot d) := by
  obtain ⟨hxu, hru, hm, hlow, hupp⟩ := h
  have hmpos : 0 < d.x*d.r := mul_pos hx hr
  have hnpos : 0 < d.n := lt_of_lt_of_le (mul_pos hx (pow_pos hr 3)) hlow
  have hspos : 0 < bRoot d := by
    exact Real.sqrt_pos.mpr (div_pos hnpos hmpos)
  have hs2 : bRoot d ^ 2 = d.n / (d.x*d.r) := by
    exact Real.sq_sqrt (div_nonneg hnpos.le hmpos.le)
  have hsle : bRoot d ≤ 1 := by
    have hq := (div_le_one hmpos).mpr hupp
    nlinarith [hs2]
  have hrsq : d.r^2 ≤ d.n / (d.x*d.r) := by
    apply (le_div_iff₀ hmpos).mpr
    nlinarith [hlow]
  have hrs : d.r ≤ bRoot d := by
    nlinarith [hs2, hrsq]
  have hnid : (d.x*d.r) * bRoot d^2 = d.n := by
    rw [hs2]
    field_simp [ne_of_gt hmpos] <;> ring
  refine ⟨⟨hspos, hsle⟩,
    ⟨div_pos hr hspos, (div_le_one hspos).mpr hrs⟩, ?_⟩
  apply BData.ext
  · rfl
  · dsimp [bParam]
    field_simp [ne_of_gt hspos] <;> ring
  · dsimp [bParam]
    rw [hm]
    field_simp [ne_of_gt hspos]
    <;> ring
  · dsimp [bParam]
    calc
      d.n = (d.x*d.r) * bRoot d^2 := hnid.symm
      _ = d.x * bRoot d ^ 3 * (d.r / bRoot d) := by
        field_simp [ne_of_gt hspos]
        <;> ring

theorem balanced_coordinate_image (d : BData) :
    (∃ x y z : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit z ∧ d = bParam x y z) ↔ BClosed d := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    exact b_param_closed hx hy hz
  · intro h
    by_cases hx : d.x = 0
    · have hm : d.m = 0 := by simpa [hx] using h.2.2.1
      have hn : d.n = 0 := by
        have hl := h.2.2.2.1
        have hu := h.2.2.2.2
        simp [hx] at hl hu
        exact le_antisymm hu hl
      refine ⟨0,d.r,1,⟨by norm_num,by norm_num⟩,h.2.1,⟨by norm_num,by norm_num⟩,?_⟩
      apply BData.ext <;> simp [bParam,hx,hm,hn]
    · by_cases hr : d.r = 0
      · have hm : d.m = 0 := by simpa [hr] using h.2.2.1
        have hn : d.n = 0 := by
          have hl := h.2.2.2.1
          have hu := h.2.2.2.2
          simp [hr] at hl hu
          exact le_antisymm hu hl
        refine ⟨d.x,0,1,h.1,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,?_⟩
        apply BData.ext <;> simp [bParam,hr,hm,hn]
      · have hxp : 0 < d.x := lt_of_le_of_ne h.1.1 (Ne.symm hx)
        have hrp : 0 < d.r := lt_of_le_of_ne h.2.1.1 (Ne.symm hr)
        obtain ⟨hy,hz,he⟩ := balanced_reconstruction d h hxp hrp
        exact ⟨d.x,bRoot d,d.r/bRoot d,h.1,posUnit_unit hy,posUnit_unit hz,he⟩

theorem balanced_finite_coordinate_image (d : BData) :
    (∃ x y z : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit z ∧ d = bParam x y z) ↔ BFinite d := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    exact b_param_finite hx hy hz
  · rintro ⟨hx,hr,hm,hlow,hupp⟩
    have hc : BClosed d := ⟨posUnit_unit hx,posUnit_unit hr,hm,hlow,hupp⟩
    obtain ⟨hy,hz,he⟩ := balanced_reconstruction d hc hx.1 hr.1
    exact ⟨d.x,bRoot d,d.r/bRoot d,hx,hy,hz,he⟩

theorem balanced_open_coordinate_image (d : BData) :
    (∃ x y z : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit z ∧ d = bParam x y z) ↔ BOpen d := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    exact b_param_open hx hy hz
  · rintro ⟨hx,hr,hm,hlow,hupp⟩
    have hc : BClosed d := ⟨openUnit_unit hx,openUnit_unit hr,hm,hlow.le,hupp.le⟩
    obtain ⟨hy,hz,he⟩ := balanced_reconstruction d hc hx.1 hr.1
    have hyne : bRoot d ≠ 1 := by
      intro hy1
      have hn := congrArg BData.n he
      simp [bParam,hy1] at hn
      linarith [hn]
    have hzne : d.r / bRoot d ≠ 1 := by
      intro hz1
      have hrid := congrArg BData.r he
      have hn := congrArg BData.n he
      simp only [bParam] at hrid hn
      rw [hz1, mul_one] at hrid hn
      rw [← hrid] at hn
      linarith [hn]
    exact ⟨d.x,bRoot d,d.r/bRoot d,hx,
      ⟨hy.1,lt_of_le_of_ne hy.2 hyne⟩,
      ⟨hz.1,lt_of_le_of_ne hz.2 hzne⟩,he⟩

theorem balanced_closed_image (u : Law) :
    BModel ClosedUnit u ↔ BHull u ∧ BClosed (bDecode u) := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    simp only [BHull, balanced, b_decode_encode]
    exact ⟨trivial,b_param_closed hx hy hz⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := (balanced_coordinate_image (bDecode u)).mpr hc
    exact ⟨x,y,z,hx,hy,hz,hh.trans (congrArg bEncode he)⟩

theorem balanced_finite_image (u : Law) :
    BModel PosUnit u ↔ BHull u ∧ BFinite (bDecode u) := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    simp only [BHull, balanced, b_decode_encode]
    exact ⟨trivial,b_param_finite hx hy hz⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := (balanced_finite_coordinate_image (bDecode u)).mpr hc
    exact ⟨x,y,z,hx,hy,hz,hh.trans (congrArg bEncode he)⟩

theorem balanced_open_image (u : Law) :
    BModel OpenUnit u ↔ BHull u ∧ BOpen (bDecode u) := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    simp only [BHull, balanced, b_decode_encode]
    exact ⟨trivial,b_param_open hx hy hz⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := (balanced_open_coordinate_image (bDecode u)).mpr hc
    exact ⟨x,y,z,hx,hy,hz,hh.trans (congrArg bEncode he)⟩

end QuintetImages
