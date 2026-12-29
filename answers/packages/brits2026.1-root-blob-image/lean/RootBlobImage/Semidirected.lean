module

public import RootBlobImage.SemidirectedDefs
public import RootBlobImage.ContinuousLift

@[expose] public section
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

def turn (a : Channel) : Channel := ⟨a.y, a.z, a.x⟩

theorem turn_adm {a : Channel} (h : Admissible a) : Admissible (turn a) := by
  refine ⟨h.y_pos,h.y_lt,h.z_pos,h.z_lt,h.x_pos,h.x_lt,?_,?_,?_⟩
  all_goals
    have h1 := h.p1_nonneg
    have h2 := h.p2_nonneg
    have h3 := h.p3_nonneg
    dsimp [p1,p2,p3,turn] at *
    linarith

theorem turn_rates {a : Channel} (h : K3Rates a) : K3Rates (turn a) :=
  ⟨h.2.1,h.2.2,h.1⟩

def IsK3Mixture (a : Channel) : Prop :=
  ∃ b c : Channel, ∃ p : ℝ, Admissible b ∧ Admissible c ∧
    K3Rates b ∧ K3Rates c ∧ 0 < p ∧ p < 1 ∧ blend p b c = a

theorem turn_mixture {a : Channel} (h : IsK3Mixture a) : IsK3Mixture (turn a) := by
  rcases h with ⟨b,c,p,hb,hc,rb,rc,hp,hq,rfl⟩
  exact ⟨turn b,turn c,p,turn_adm hb,turn_adm hc,turn_rates rb,turn_rates rc,hp,hq,rfl⟩

theorem k3_side {u z : ℝ} (hu : 0 < u) (hu' : u < 1) (hz : 0 < z) (hz' : z < 1) :
    Admissible ⟨u,u*z,z⟩ ∧ Admissible ⟨u*z,u,z⟩ ∧
    K3Rates ⟨u,u*z,z⟩ ∧ K3Rates ⟨u*z,u,z⟩ := by
  have h := mul_pos hu hz
  have h' : u*z < 1 := by nlinarith
  have ha := mul_pos (sub_pos.mpr hu') (sub_pos.mpr hz')
  have hb := mul_pos (sub_pos.mpr hu') (show 0 < 1+z by linarith)
  have hc := mul_pos (sub_pos.mpr hz') (show 0 < 1+u by linarith)
  have hd := mul_pos hu (show 0 < 1-z*z by nlinarith)
  have he := mul_pos hz (show 0 < 1-u*u by nlinarith)
  refine ⟨⟨hu,hu',h,h',hz,hz',?_,?_,?_⟩,⟨h,h',hu,hu',hz,hz',?_,?_,?_⟩,
    ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> dsimp [p1,p2,p3] <;> linarith

theorem k3_slice {x y z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hx : x < 1) (hy : y < 1) (h1 : z ≤ x) (h2 : z ≤ y) (h3 : x+y < 1+z) :
    IsK3Mixture ⟨x,y,z⟩ := by
  let u := (x+y)/(1+z)
  have hd : 0 < 1+z := by linarith
  have hu : 0 < u := div_pos (by linarith) hd
  have hu' : u < 1 := (div_lt_iff₀ hd).2 (by linarith)
  have he : u * (1+z) = x+y := div_mul_cancel₀ _ hd.ne'
  have hux : x < u := (lt_div_iff₀ hd).2 (by nlinarith)
  have huy : y < u := (lt_div_iff₀ hd).2 (by nlinarith)
  have hp : 0 < u-u*z := by nlinarith
  let p := (x-u*z)/(u-u*z)
  obtain ⟨ha,hb,ra,rb⟩ := k3_side hu hu' hz hz'
  refine ⟨⟨u,u*z,z⟩,⟨u*z,u,z⟩,p,ha,hb,ra,rb,div_pos (by linarith) hp,
    (div_lt_iff₀ hp).2 (by linarith),?_⟩
  have hf : p * (u-u*z) = x-u*z := div_mul_cancel₀ _ hp.ne'
  ext <;> dsimp [blend] <;> linarith

theorem k3_mixture {a : Channel} (h : Strict a) : IsK3Mixture a := by
  have hx := h.adm.x_pos
  have hy := h.adm.y_pos
  have hz := h.adm.z_pos
  have ux := h.adm.x_lt
  have uy := h.adm.y_lt
  have uz := h.adm.z_lt
  have h1 := h.p1_pos
  have h2 := h.p2_pos
  have h3 := h.p3_pos
  dsimp [p1,p2,p3] at h1 h2 h3
  by_cases hm : a.z ≤ a.x ∧ a.z ≤ a.y
  · exact k3_slice hz uz ux uy hm.1 hm.2 (by linarith)
  by_cases hn : a.x ≤ a.y
  · exact turn_mixture (turn_mixture (k3_slice hx ux uy uz hn (by grind) (by linarith)))
  · exact turn_mixture (k3_slice hy uy uz ux (by grind) (by linarith) (by linarith))

noncomputable def k3Lift (b c : Channel) (p t : ℝ) : Blob :=
  ⟨jc t,jc t,b,c,jc t,jc t,jc t,jc t,p,1/2⟩

theorem k3_lift_formula (b c : Channel) (p t : ℝ) :
    effective (k3Lift b c p t) = mul (jc (contraction t)) (blend p b c) := by
  ext <;> dsimp [k3Lift,effective,blend,pathUU,pathUV,pathVU,pathVV,jc,mul,contraction] <;> ring

theorem k3_jc {t : ℝ} (ht : 0 < t) (ht' : t < 1) : K3Rates (jc t) := by
  have h : t*t ≤ t := by nlinarith
  exact ⟨h,h,h⟩

/-- Independent edge generators permit the full strict stochastic diamond image. -/
theorem k3_rate_image_iff (a : Channel) :
    (∃ b : Blob, SemiValid b ∧ K3Edges b ∧ effective b = a) ↔ Strict a := by
  constructor
  · rintro ⟨b,hb,_,rfl⟩
    exact semi_effective_strict hb
  · intro h
    let t := liftTime a
    obtain ⟨ht,ht'⟩ := liftTime_bounds h
    obtain ⟨b,c,p,hb,hc,rb,rc,hp,hp',he⟩ := k3_mixture (amplified_strict h)
    have hj := (jc_strict ht ht').adm
    have rj := k3_jc ht ht'
    have r2 : K3Rates (mul (jc t) (jc t)) :=
      k3_jc (mul_pos ht ht) (show liftTime a * liftTime a < 1 by nlinarith)
    refine ⟨k3Lift b c p t, valid_semivalid ?_,⟨r2,rb,rc,rj,rj,rj,rj⟩,?_⟩
    · exact ⟨hj,hj,hb,hc,hj,hj,hj,hj,hp,hp',by norm_num [k3Lift],by norm_num [k3Lift]⟩
    · rw [k3_lift_formula,he]
      have hs := (contraction_gap h).1.ne'
      ext <;> dsimp [jc,mul,amplify,t] <;> field_simp

end RootBlobImage
