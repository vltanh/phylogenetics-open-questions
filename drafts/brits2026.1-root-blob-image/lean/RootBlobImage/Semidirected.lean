import RootBlobImage.SemidirectedDefs
import RootBlobImage.ContinuousLift

namespace RootBlobImage

theorem center_is_arbitrary (e : Channel) : mul e ⟨1,1,1⟩ = e := by
  ext <;> simp [mul]

theorem channel_mul_comm (a b : Channel) : mul a b = mul b a := by
  ext <;> dsimp [mul] <;> ring

/-- Re-encoding the one actual central edge does not change the effective map. -/
theorem effective_depends_only_on_center (b : Blob) (rU rV : Channel)
    (h : mul rU rV = mul b.rootU b.rootV) :
    effective {b with rootU := rU, rootV := rV} = effective b := by
  have hrev : mul rV rU = mul b.rootV b.rootU := by
    rw [channel_mul_comm rV rU,channel_mul_comm b.rootV b.rootU]
    exact h
  simp only [effective,pathUU,pathUV,pathVU,pathVV,h,hrev]

/-- The literal displayed-tree map also depends only on that actual edge. -/
theorem network_depends_only_on_center (a b c d : Channel) (n : Blob)
    (rU rV : Channel) (h : mul rU rV = mul n.rootU n.rootV)
    (i j k l : State) :
    network a b c d {n with rootU := rU, rootV := rV} i j k l =
      network a b c d n i j k l := by
  rw [network_reduction,network_reduction,effective_depends_only_on_center n rU rV h]

theorem valid_semivalid {b : Blob} (h : Valid b) : SemiValid b :=
  ⟨mul_admissible h.rootU_adm h.rootV_adm,h.uL_adm,h.vL_adm,h.uR_adm,h.vR_adm,
    h.outL_adm,h.outR_adm,h.left_pos,h.left_lt,h.right_pos,h.right_lt⟩

theorem family_mul {f : Family} {a b : Channel}
    (ha : InFamily f a) (hb : InFamily f b) : InFamily f (mul a b) := by
  cases f <;> simp_all [InFamily,mul]

theorem family_semifamily {f : Family} {b : Blob} (h : HasFamily f b) :
    SemiFamily f b := by
  obtain ⟨hrU,hrV,huL,hvL,huR,hvR,hoL,hoR⟩ := h
  exact ⟨family_mul hrU hrV,huL,hvL,huR,hvR,hoL,hoR⟩

theorem rate_semirate {b : Blob} (h : RateBlob b) : SemiRateBlob b := by
  obtain ⟨hrU,hrV,huL,hvL,huR,hvR,hoL,hoR⟩ := h
  have hroot : RateCompatible (mul b.rootU b.rootV) :=
    sub_nonneg.mp (squareGap_mul_nonneg _ _ (sub_nonneg.mpr hrU) (sub_nonneg.mpr hrV))
  exact ⟨hroot,huL,hvL,huR,hvR,hoL,hoR⟩

theorem semi_effective_strict {b : Blob} (h : SemiValid b) : Strict (effective b) := by
  have hout := mul_admissible h.outL_adm h.outR_adm
  have hrev : Admissible (mul b.rootV b.rootU) := by
    rw [channel_mul_comm]
    exact h.center_adm
  have huu : Strict (pathUU b) :=
    mul_strict hout (mul_admissible h.uL_adm h.uR_adm)
  have huv : Strict (pathUV b) :=
    mul_strict hout (mul_admissible (mul_admissible h.uL_adm h.center_adm) h.vR_adm)
  have hvu : Strict (pathVU b) :=
    mul_strict hout (mul_admissible (mul_admissible h.vL_adm hrev) h.uR_adm)
  have hvv : Strict (pathVV b) :=
    mul_strict hout (mul_admissible h.vL_adm h.vR_adm)
  exact blend_strict h.left_pos h.left_lt
    (blend_strict h.right_pos h.right_lt huu huv)
    (blend_strict h.right_pos h.right_lt hvu hvv)

theorem semi_effective_image_iff (f : Family) {a : Channel} (hf : InFamily f a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily f b ∧ effective b = a) ↔ Strict a := by
  constructor
  · rintro ⟨b,hb,_,he⟩
    rw [← he]
    exact semi_effective_strict hb
  · intro h
    exact ⟨lift a,valid_semivalid (lift_valid h),
      family_semifamily (lift_has_family hf),lift_effective h⟩

theorem semi_quartet_image_iff (f : Family)
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily f e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily f n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      Strict e := by
  constructor
  · rintro ⟨A,B,C,D,n,hn,_,h⟩
    have hs := semi_effective_strict hn
    have heq : e = effective n := internal_unique ha hb hc hd he hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
    rw [heq]
    exact hs
  · intro h
    refine ⟨a,b,c,d,lift e,valid_semivalid (lift_valid h),
      family_semifamily (lift_has_family hf),?_⟩
    intro i j k l
    rw [network_reduction,lift_effective h]

theorem semi_path_gaps (b : Blob) (h : SemiRateBlob b) :
    0 ≤ squareGap (pathUU b) ∧ 0 ≤ squareGap (pathUV b) ∧
    0 ≤ squareGap (pathVU b) ∧ 0 ≤ squareGap (pathVV b) := by
  rcases h with ⟨hr,huL,hvL,huR,hvR,hoL,hoR⟩
  have hr' : 0 ≤ squareGap (mul b.rootU b.rootV) := sub_nonneg.mpr hr
  have hrev : 0 ≤ squareGap (mul b.rootV b.rootU) := by
    rw [channel_mul_comm]
    exact hr'
  have huL' : 0 ≤ squareGap b.uL := sub_nonneg.mpr huL
  have hvL' : 0 ≤ squareGap b.vL := sub_nonneg.mpr hvL
  have huR' : 0 ≤ squareGap b.uR := sub_nonneg.mpr huR
  have hvR' : 0 ≤ squareGap b.vR := sub_nonneg.mpr hvR
  have ho := squareGap_mul_nonneg b.outL b.outR (sub_nonneg.mpr hoL) (sub_nonneg.mpr hoR)
  refine ⟨?_,?_,?_,?_⟩
  · exact squareGap_mul_nonneg _ _ ho (squareGap_mul_nonneg _ _ huL' huR')
  · exact squareGap_mul_nonneg _ _ ho
      (squareGap_mul_nonneg _ _ (squareGap_mul_nonneg _ _ huL' hr') hvR')
  · exact squareGap_mul_nonneg _ _ ho
      (squareGap_mul_nonneg _ _ (squareGap_mul_nonneg _ _ hvL' hrev) huR')
  · exact squareGap_mul_nonneg _ _ ho (squareGap_mul_nonneg _ _ hvL' hvR')

theorem semi_path_cross_strict (b : Blob) (h : SemiValid b) :
    (pathUV b).x * (pathVU b).x < (pathUU b).x * (pathVV b).x := by
  have hr0 : 0 < b.rootU.x*b.rootV.x := h.center_adm.x_pos
  have hr1 : b.rootU.x*b.rootV.x < 1 := h.center_adm.x_lt
  have hs : (b.rootU.x*b.rootV.x)^2 < 1 := by nlinarith
  have hpos : 0 < (pathUU b).x*(pathVV b).x := by
    dsimp [pathUU,pathVV,mul]
    exact mul_pos
      (mul_pos (mul_pos h.outL_adm.x_pos h.outR_adm.x_pos)
        (mul_pos h.uL_adm.x_pos h.uR_adm.x_pos))
      (mul_pos (mul_pos h.outL_adm.x_pos h.outR_adm.x_pos)
        (mul_pos h.vL_adm.x_pos h.vR_adm.x_pos))
  have hid : (pathUV b).x*(pathVU b).x =
      ((pathUU b).x*(pathVV b).x)*(b.rootU.x*b.rootV.x)^2 := by
    dsimp [pathUU,pathUV,pathVU,pathVV,mul]
    ring
  rw [hid]
  nlinarith

theorem semi_effective_rate_strict (b : Blob) (hv : SemiValid b)
    (hc : SemiRateBlob b) : RateInterior (effective b) := by
  obtain ⟨hUU,hUV,hVU,hVV⟩ := semi_path_gaps b hc
  let u := blend b.rightWeight (pathUU b) (pathUV b)
  let v := blend b.rightWeight (pathVU b) (pathVV b)
  have hu : 0 ≤ squareGap u := squareGap_blend_nonneg _ _ _
    hv.right_pos.le hv.right_lt.le hUU hUV
  have hw : 0 ≤ squareGap v := squareGap_blend_nonneg _ _ _
    hv.right_pos.le hv.right_lt.le hVU hVV
  have hg : 0 ≤ squareGap (effective b) := squareGap_blend_nonneg _ _ _
    hv.left_pos.le hv.left_lt.le hu hw
  have hpos : 0 < squareGap (effective b) := by
    by_contra hn
    have hz : squareGap (blend b.leftWeight u v) = 0 := by
      change squareGap (effective b) = 0
      linarith
    obtain ⟨huz,hvz,huv⟩ := squareGap_blend_zero _ _ _ hv.left_pos hv.left_lt hu hw hz
    obtain ⟨_,_,hAB⟩ := squareGap_blend_zero _ _ _ hv.right_pos hv.right_lt hUU hUV huz
    obtain ⟨_,_,hCD⟩ := squareGap_blend_zero _ _ _ hv.right_pos hv.right_lt hVU hVV hvz
    have hAC : (pathUU b).x = (pathVU b).x := by
      change b.rightWeight*(pathUU b).x + (1-b.rightWeight)*(pathUV b).x =
        b.rightWeight*(pathVU b).x + (1-b.rightWeight)*(pathVV b).x at huv
      rw [hAB,hCD] at huv
      nlinarith
    have hcross := semi_path_cross_strict b hv
    rw [← hAB,← hCD,← hAC] at hcross
    exact lt_irrefl _ hcross
  exact sub_pos.mp hpos

theorem semi_continuous_image_iff {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) :
    (∃ b : Blob, SemiValid b ∧ SemiFamily .K2P b ∧ SemiRateBlob b ∧ effective b = a) ↔
      RateInterior a := by
  constructor
  · rintro ⟨b,hb,_,hr,he⟩
    rw [← he]
    exact semi_effective_rate_strict b hb hr
  · intro hr
    exact ⟨rateLift a,valid_semivalid (rateLift_valid ha hf hr),
      family_semifamily (liftAt_has_family hf (rateTime a)),
      rate_semirate (rateLift_compatible ha hf hr),rateLift_effective ha hf hr⟩

theorem semi_continuous_quartet_image_iff
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily .K2P e) :
    (∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiFamily .K2P n ∧ SemiRateBlob n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      RateInterior e := by
  constructor
  · rintro ⟨A,B,C,D,n,hn,_,hr,h⟩
    have hs := semi_effective_strict hn
    have heq : e = effective n := internal_unique ha hb hc hd he hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
    rw [heq]
    exact semi_effective_rate_strict n hn hr
  · intro hr
    refine ⟨a,b,c,d,rateLift e,valid_semivalid (rateLift_valid he hf hr),
      family_semifamily (liftAt_has_family hf (rateTime e)),
      rate_semirate (rateLift_compatible he hf hr),?_⟩
    intro i j k l
    rw [network_reduction,rateLift_effective he hf hr]

theorem semi_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  rintro ⟨A,B,C,D,n,hn,h⟩
  have hs := semi_effective_strict hn
  have heq : boundary = effective n :=
    internal_unique ha hb hc hd boundary_admissible hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
  rw [← heq] at hs
  exact boundary_not_strict hs

theorem semi_continuous_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, SemiValid n ∧ SemiRateBlob n ∧
      (∀ i j k l,
        quartet a b c d continuousBoundary i j k l = network A B C D n i j k l) := by
  rintro ⟨A,B,C,D,n,hn,hr,h⟩
  have hs := semi_effective_strict hn
  have heq : continuousBoundary = effective n :=
    internal_unique ha hb hc hd continuous_boundary_strict.adm hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
  have hg := semi_effective_rate_strict n hn hr
  rw [← heq] at hg
  norm_num [RateInterior,continuousBoundary] at hg

end RootBlobImage
