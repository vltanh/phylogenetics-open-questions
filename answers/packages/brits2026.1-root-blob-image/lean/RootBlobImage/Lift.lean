module

public import RootBlobImage.Channels

@[expose] public section
namespace RootBlobImage

theorem margin_pos {a : Channel} (h : Strict a) : 0 < margin a := by
  have h1 : 0 < 1-a.x := sub_pos.mpr h.adm.x_lt
  have h2 : 0 < 1-a.y := sub_pos.mpr h.adm.y_lt
  have h3 : 0 < 1-a.z := sub_pos.mpr h.adm.z_lt
  have h4 : 0 < 1+a.x-a.y-a.z := by
    have := h.p1_pos
    dsimp [p1] at this
    linarith
  have h5 : 0 < 1-a.x+a.y-a.z := by
    have := h.p2_pos
    dsimp [p2] at this
    linarith
  have h6 : 0 < 1-a.x-a.y+a.z := by
    have := h.p3_pos
    dsimp [p3] at this
    linarith
  dsimp [margin]
  exact lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 (lt_min h5 h6))))

theorem margin_bounds (a : Channel) :
    margin a ≤ 1-a.x ∧ margin a ≤ 1-a.y ∧ margin a ≤ 1-a.z ∧
    margin a ≤ 1+a.x-a.y-a.z ∧ margin a ≤ 1-a.x+a.y-a.z ∧
    margin a ≤ 1-a.x-a.y+a.z := by
  have h : margin a ≤ margin a := le_rfl
  change margin a ≤ min (1-a.x) (min (1-a.y) (min (1-a.z)
    (min (1+a.x-a.y-a.z) (min (1-a.x+a.y-a.z) (1-a.x-a.y+a.z))))) at h
  simpa only [le_min_iff] using h

theorem liftTime_bounds {a : Channel} (h : Strict a) :
    0 < liftTime a ∧ liftTime a < 1 := by
  have hm0 := margin_pos h
  have hm1 := (margin_bounds a).1
  have hx := h.adm.x_pos
  dsimp [liftTime]
  constructor <;> linarith

theorem contraction_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - 4*(1-t) ≤ contraction t := by
  have hp : 0 ≤ (1-t)^2 * (t^3 + 2*t^2 + 4*t + 6) := by positivity
  dsimp [contraction]
  nlinarith

theorem contraction_gap {a : Channel} (h : Strict a) :
    0 < contraction (liftTime a) ∧
    1 - margin a < contraction (liftTime a) := by
  have ht := liftTime_bounds h
  have hm := margin_pos h
  have hl := contraction_lower ht.1.le
  constructor
  · have ht0 := ht.1
    dsimp [contraction]
    positivity
  · dsimp [liftTime] at hl ⊢
    linarith

theorem amplify_p1 (a : Channel) {c : ℝ} (hc : c ≠ 0) :
    p1 (amplify a c) = (c+a.x-a.y-a.z)/(4*c) := by
  dsimp [p1,amplify]
  field_simp [hc]
theorem amplify_p2 (a : Channel) {c : ℝ} (hc : c ≠ 0) :
    p2 (amplify a c) = (c-a.x+a.y-a.z)/(4*c) := by
  dsimp [p2,amplify]
  field_simp [hc]
theorem amplify_p3 (a : Channel) {c : ℝ} (hc : c ≠ 0) :
    p3 (amplify a c) = (c-a.x-a.y+a.z)/(4*c) := by
  dsimp [p3,amplify]
  field_simp [hc]

theorem amplified_strict_of_gap {a : Channel} {c : ℝ} (h : Strict a)
    (hc0 : 0 < c) (hc : 1-margin a < c) : Strict (amplify a c) := by
  obtain ⟨hm1,hm2,hm3,hm4,hm5,hm6⟩ := margin_bounds a
  have hx : a.x < c := by linarith
  have hy : a.y < c := by linarith
  have hz : a.z < c := by linarith
  have hx1 : a.x/c < 1 := by
    apply (div_lt_iff₀ hc0).2
    simpa using hx
  have hy1 : a.y/c < 1 := by
    apply (div_lt_iff₀ hc0).2
    simpa using hy
  have hz1 : a.z/c < 1 := by
    apply (div_lt_iff₀ hc0).2
    simpa using hz
  have h1 : 0 < p1 (amplify a c) := by
    rw [amplify_p1 a (ne_of_gt hc0)]
    exact div_pos (by linarith) (by positivity)
  have h2 : 0 < p2 (amplify a c) := by
    rw [amplify_p2 a (ne_of_gt hc0)]
    exact div_pos (by linarith) (by positivity)
  have h3 : 0 < p3 (amplify a c) := by
    rw [amplify_p3 a (ne_of_gt hc0)]
    exact div_pos (by linarith) (by positivity)
  refine ⟨?_,h1,h2,h3⟩
  exact ⟨div_pos h.adm.x_pos hc0,hx1,div_pos h.adm.y_pos hc0,hy1,
    div_pos h.adm.z_pos hc0,hz1,h1.le,h2.le,h3.le⟩

theorem amplified_strict {a : Channel} (h : Strict a) :
    Strict (amplify a (contraction (liftTime a))) :=
  amplified_strict_of_gap h (contraction_gap h).1 (contraction_gap h).2

theorem liftAt_valid {a : Channel} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (ha : Admissible (amplify a (contraction t))) :
    Valid (liftAt a t) := by
  have hj := (jc_strict ht0 ht1).adm
  refine ⟨hj,hj,hj,hj,hj,hj,ha,hj,?_,?_,?_,?_⟩ <;>
    norm_num [liftAt]

theorem lift_valid {a : Channel} (h : Strict a) : Valid (lift a) := by
  have ht := liftTime_bounds h
  have hj := (jc_strict ht.1 ht.2).adm
  have ha := (amplified_strict h).adm
  refine ⟨hj,hj,hj,hj,hj,hj,ha,hj,?_,?_,?_,?_⟩ <;>
    norm_num [lift,liftAt]

theorem liftAt_effective (a : Channel) {t : ℝ} (hc : contraction t ≠ 0) :
    effective (liftAt a t) = a := by
  apply Channel.ext <;>
    dsimp [effective,pathUU,pathUV,pathVU,pathVV,liftAt,mul,blend,jc,amplify] <;>
    field_simp [hc] <;>
    dsimp [contraction] <;> ring

theorem lift_effective {a : Channel} (h : Strict a) : effective (lift a) = a := by
  have hc : contraction (liftTime a) ≠ 0 := ne_of_gt (contraction_gap h).1
  exact liftAt_effective a hc

theorem jc_in_family (f : Family) (t : ℝ) : InFamily f (jc t) := by
  cases f <;> simp [InFamily,jc]

theorem amplify_in_family {f : Family} {a : Channel} (h : InFamily f a) (c : ℝ) :
    InFamily f (amplify a c) := by
  cases f <;> simp_all [InFamily,amplify]

theorem lift_has_family {f : Family} {a : Channel} (h : InFamily f a) :
    HasFamily f (lift a) := by
  have hj := jc_in_family f (liftTime a)
  have ha := amplify_in_family h (contraction (liftTime a))
  exact ⟨hj,hj,hj,hj,hj,hj,ha,hj⟩

theorem liftAt_has_family {f : Family} {a : Channel} (h : InFamily f a) (t : ℝ) :
    HasFamily f (liftAt a t) := by
  have hj := jc_in_family f t
  have ha := amplify_in_family h (contraction t)
  exact ⟨hj,hj,hj,hj,hj,hj,ha,hj⟩

/- Exact effective-channel image, with a finite rational construction. -/
theorem effective_image_iff (f : Family) {a : Channel} (hf : InFamily f a) :
    (∃ b : Blob, Valid b ∧ HasFamily f b ∧ effective b = a) ↔ Strict a := by
  constructor
  · rintro ⟨b,hb,_,he⟩
    rw [← he]
    exact effective_strict hb
  · intro h
    exact ⟨lift a,lift_valid h,lift_has_family hf,lift_effective h⟩

end RootBlobImage
