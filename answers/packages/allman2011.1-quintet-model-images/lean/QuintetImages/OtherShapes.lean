import QuintetImages.Balanced

noncomputable section
namespace QuintetImages

lemma c_param_closed {x y w : ℝ} (hx : ClosedUnit x) (hy : ClosedUnit y) (hw : ClosedUnit w) :
    CClosed (cParam x y w) := by
  have hn : 0 ≤ x*y^3 := mul_nonneg hx.1 (pow_nonneg hy.1 3)
  refine ⟨hx,hy,rfl,?_,mul_nonneg hn hw.1,?_⟩
  · dsimp [cParam]; ring
  · change x*y^3*w ≤ x*y^3
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hw.2)]

lemma p_param_closed {x y w : ℝ} (hx : ClosedUnit x) (hy : ClosedUnit y) (hw : ClosedUnit w) :
    PClosed (pParam x y w) := by
  have hm : 0 ≤ x*y := mul_nonneg hx.1 hy.1
  refine ⟨hx,hy,rfl,mul_nonneg hm hw.1,?_⟩
  change x*y*w ≤ x*y
  nlinarith [mul_nonneg hm (sub_nonneg.mpr hw.2)]

lemma c_param_finite {x y w : ℝ} (hx : PosUnit x) (hy : PosUnit y) (hw : PosUnit w) :
    CFinite (cParam x y w) := by
  have hc := c_param_closed (posUnit_unit hx) (posUnit_unit hy) (posUnit_unit hw)
  exact ⟨hx,hy,rfl,hc.2.2.2.1,mul_pos (mul_pos hx.1 (pow_pos hy.1 3)) hw.1,hc.2.2.2.2.2⟩

lemma p_param_finite {x y w : ℝ} (hx : PosUnit x) (hy : PosUnit y) (hw : PosUnit w) :
    PFinite (pParam x y w) := by
  have hc := p_param_closed (posUnit_unit hx) (posUnit_unit hy) (posUnit_unit hw)
  exact ⟨hx,hy,rfl,mul_pos (mul_pos hx.1 hy.1) hw.1,hc.2.2.2.2⟩

lemma c_param_open {x y w : ℝ} (hx : OpenUnit x) (hy : OpenUnit y) (hw : OpenUnit w) :
    COpen (cParam x y w) := by
  have hn : 0 < x*y^3 := mul_pos hx.1 (pow_pos hy.1 3)
  refine ⟨hx,hy,rfl,?_,mul_pos hn hw.1,?_⟩
  · dsimp [cParam]; ring
  · change x*y^3*w < x*y^3
    simpa using mul_lt_mul_of_pos_left hw.2 hn

lemma p_param_open {x y w : ℝ} (hx : OpenUnit x) (hy : OpenUnit y) (hw : OpenUnit w) :
    POpen (pParam x y w) := by
  have hm : 0 < x*y := mul_pos hx.1 hy.1
  refine ⟨hx,hy,rfl,mul_pos hm hw.1,?_⟩
  change x*y*w < x*y
  simpa using mul_lt_mul_of_pos_left hw.2 hm

lemma c_n_identity (d : CData) (h : CClosed d) : d.n = d.x*d.y^3 := by
  rw [h.2.2.2.1,h.2.2.1]
  ring

theorem caterpillar_reconstruction (d : CData) (h : CClosed d)
    (hx : 0 < d.x) (hy : 0 < d.y) :
    ClosedUnit (d.p/d.n) ∧ d = cParam d.x d.y (d.p/d.n) := by
  have hnid := c_n_identity d h
  have hnpos : 0 < d.n := by rw [hnid]; exact mul_pos hx (pow_pos hy 3)
  refine ⟨⟨div_nonneg h.2.2.2.2.1 hnpos.le,
    (div_le_one hnpos).mpr h.2.2.2.2.2⟩,?_⟩
  apply CData.ext
  · rfl
  · rfl
  · exact h.2.2.1
  · exact hnid
  · change d.p = d.x*d.y^3*(d.p/d.n)
    rw [← hnid]
    field_simp [ne_of_gt hnpos] <;> ring

theorem pseudo_reconstruction (d : PData) (h : PClosed d)
    (hx : 0 < d.x) (hy : 0 < d.y) :
    ClosedUnit (d.p/d.m) ∧ d = pParam d.x d.y (d.p/d.m) := by
  have hmpos : 0 < d.m := by rw [h.2.2.1]; exact mul_pos hx hy
  refine ⟨⟨div_nonneg h.2.2.2.1 hmpos.le,
    (div_le_one hmpos).mpr h.2.2.2.2⟩,?_⟩
  apply PData.ext
  · rfl
  · rfl
  · exact h.2.2.1
  · change d.p = d.x*d.y*(d.p/d.m)
    rw [← h.2.2.1]
    field_simp [ne_of_gt hmpos] <;> ring

theorem caterpillar_coordinate_image (d : CData) :
    (∃ x y w : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit w ∧ d = cParam x y w) ↔ CClosed d := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    exact c_param_closed hx hy hw
  · intro h
    have hnid := c_n_identity d h
    have hn : 0 ≤ d.n := by rw [hnid]; exact mul_nonneg h.1.1 (pow_nonneg h.2.1.1 3)
    obtain ⟨w,hw,hprod⟩ := scaled_interval hn h.2.2.2.2.1 h.2.2.2.2.2
    refine ⟨d.x,d.y,w,h.1,h.2.1,hw,?_⟩
    apply CData.ext
    · rfl
    · rfl
    · exact h.2.2.1
    · exact hnid
    · change d.p = d.x*d.y^3*w
      rw [← hnid]
      exact hprod.symm

theorem pseudo_coordinate_image (d : PData) :
    (∃ x y w : ℝ, ClosedUnit x ∧ ClosedUnit y ∧ ClosedUnit w ∧ d = pParam x y w) ↔ PClosed d := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    exact p_param_closed hx hy hw
  · intro h
    have hm : 0 ≤ d.m := by rw [h.2.2.1]; exact mul_nonneg h.1.1 h.2.1.1
    obtain ⟨w,hw,hprod⟩ := scaled_interval hm h.2.2.2.1 h.2.2.2.2
    refine ⟨d.x,d.y,w,h.1,h.2.1,hw,?_⟩
    apply PData.ext
    · rfl
    · rfl
    · exact h.2.2.1
    · change d.p = d.x*d.y*w
      rw [← h.2.2.1]
      exact hprod.symm

theorem caterpillar_finite_coordinate_image (d : CData) :
    (∃ x y w : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit w ∧ d = cParam x y w) ↔ CFinite d := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    exact c_param_finite hx hy hw
  · rintro ⟨hx,hy,hm,hn,hp,hP⟩
    have hc : CClosed d := ⟨posUnit_unit hx,posUnit_unit hy,hm,hn,hp.le,hP⟩
    obtain ⟨hw,he⟩ := caterpillar_reconstruction d hc hx.1 hy.1
    have hnpos : 0 < d.n := by rw [c_n_identity d hc]; exact mul_pos hx.1 (pow_pos hy.1 3)
    exact ⟨d.x,d.y,d.p/d.n,hx,hy,⟨div_pos hp hnpos,hw.2⟩,he⟩

theorem pseudo_finite_coordinate_image (d : PData) :
    (∃ x y w : ℝ, PosUnit x ∧ PosUnit y ∧ PosUnit w ∧ d = pParam x y w) ↔ PFinite d := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    exact p_param_finite hx hy hw
  · rintro ⟨hx,hy,hm,hp,hP⟩
    have hc : PClosed d := ⟨posUnit_unit hx,posUnit_unit hy,hm,hp.le,hP⟩
    obtain ⟨hw,he⟩ := pseudo_reconstruction d hc hx.1 hy.1
    have hmpos : 0 < d.m := by rw [hm]; exact mul_pos hx.1 hy.1
    exact ⟨d.x,d.y,d.p/d.m,hx,hy,⟨div_pos hp hmpos,hw.2⟩,he⟩

theorem caterpillar_open_coordinate_image (d : CData) :
    (∃ x y w : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit w ∧ d = cParam x y w) ↔ COpen d := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    exact c_param_open hx hy hw
  · rintro ⟨hx,hy,hm,hn,hp,hP⟩
    have hc : CClosed d := ⟨openUnit_unit hx,openUnit_unit hy,hm,hn,hp.le,hP.le⟩
    obtain ⟨_,he⟩ := caterpillar_reconstruction d hc hx.1 hy.1
    have hnpos : 0 < d.n := by rw [c_n_identity d hc]; exact mul_pos hx.1 (pow_pos hy.1 3)
    exact ⟨d.x,d.y,d.p/d.n,hx,hy,
      ⟨div_pos hp hnpos,(div_lt_one hnpos).mpr hP⟩,he⟩

theorem pseudo_open_coordinate_image (d : PData) :
    (∃ x y w : ℝ, OpenUnit x ∧ OpenUnit y ∧ OpenUnit w ∧ d = pParam x y w) ↔ POpen d := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    exact p_param_open hx hy hw
  · rintro ⟨hx,hy,hm,hp,hP⟩
    have hc : PClosed d := ⟨openUnit_unit hx,openUnit_unit hy,hm,hp.le,hP.le⟩
    obtain ⟨_,he⟩ := pseudo_reconstruction d hc hx.1 hy.1
    have hmpos : 0 < d.m := by rw [hm]; exact mul_pos hx.1 hy.1
    exact ⟨d.x,d.y,d.p/d.m,hx,hy,
      ⟨div_pos hp hmpos,(div_lt_one hmpos).mpr hP⟩,he⟩

theorem caterpillar_closed_image (u : Law) :
    CModel ClosedUnit u ↔ CHull u ∧ CClosed (cDecode u) := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    simp only [CHull,caterpillar,c_decode_encode]
    exact ⟨trivial,c_param_closed hx hy hw⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,w,hx,hy,hw,he⟩ := (caterpillar_coordinate_image (cDecode u)).mpr hc
    exact ⟨x,y,w,hx,hy,hw,hh.trans (congrArg cEncode he)⟩

theorem caterpillar_finite_image (u : Law) :
    CModel PosUnit u ↔ CHull u ∧ CFinite (cDecode u) := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    simp only [CHull,caterpillar,c_decode_encode]
    exact ⟨trivial,c_param_finite hx hy hw⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,w,hx,hy,hw,he⟩ := (caterpillar_finite_coordinate_image (cDecode u)).mpr hc
    exact ⟨x,y,w,hx,hy,hw,hh.trans (congrArg cEncode he)⟩

theorem caterpillar_open_image (u : Law) :
    CModel OpenUnit u ↔ CHull u ∧ COpen (cDecode u) := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    simp only [CHull,caterpillar,c_decode_encode]
    exact ⟨trivial,c_param_open hx hy hw⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,w,hx,hy,hw,he⟩ := (caterpillar_open_coordinate_image (cDecode u)).mpr hc
    exact ⟨x,y,w,hx,hy,hw,hh.trans (congrArg cEncode he)⟩

theorem pseudo_closed_image (u : Law) :
    PModel ClosedUnit u ↔ PHull u ∧ PClosed (pDecode u) := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    simp only [PHull,pseudocaterpillar,p_decode_encode]
    exact ⟨trivial,p_param_closed hx hy hw⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,w,hx,hy,hw,he⟩ := (pseudo_coordinate_image (pDecode u)).mpr hc
    exact ⟨x,y,w,hx,hy,hw,hh.trans (congrArg pEncode he)⟩

theorem pseudo_finite_image (u : Law) :
    PModel PosUnit u ↔ PHull u ∧ PFinite (pDecode u) := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    simp only [PHull,pseudocaterpillar,p_decode_encode]
    exact ⟨trivial,p_param_finite hx hy hw⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,w,hx,hy,hw,he⟩ := (pseudo_finite_coordinate_image (pDecode u)).mpr hc
    exact ⟨x,y,w,hx,hy,hw,hh.trans (congrArg pEncode he)⟩

theorem pseudo_open_image (u : Law) :
    PModel OpenUnit u ↔ PHull u ∧ POpen (pDecode u) := by
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,rfl⟩
    simp only [PHull,pseudocaterpillar,p_decode_encode]
    exact ⟨trivial,p_param_open hx hy hw⟩
  · rintro ⟨hh,hc⟩
    obtain ⟨x,y,w,hx,hy,hw,he⟩ := (pseudo_open_coordinate_image (pDecode u)).mpr hc
    exact ⟨x,y,w,hx,hy,hw,hh.trans (congrArg pEncode he)⟩

end QuintetImages
