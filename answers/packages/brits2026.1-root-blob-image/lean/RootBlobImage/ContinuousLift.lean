module

public import RootBlobImage.Continuous
public import RootBlobImage.Quartet

@[expose] public section
namespace RootBlobImage

theorem continuous_is_strict {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateCompatible a) : Strict a := by
  have hxz : a.x = a.z := hf
  have hrate : a.x^2 ≤ a.y := hr
  have hsq : 0 < (1-a.x)*(1-a.x) :=
    mul_pos (sub_pos.mpr ha.x_lt) (sub_pos.mpr ha.x_lt)
  refine ⟨ha,?_,?_,?_⟩
  · dsimp [p1]
    rw [← hxz]
    linarith [ha.y_lt]
  · dsimp [p2]
    rw [← hxz]
    nlinarith
  · dsimp [p3]
    rw [← hxz]
    linarith [ha.y_lt]

theorem jc_rate {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : RateCompatible (jc t) := by
  have hp := mul_pos ht0 (sub_pos.mpr ht1)
  dsimp [RateCompatible,jc]
  nlinarith

theorem rateMargin_pos {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : 0 < rateMargin a := by
  have hs := continuous_is_strict ha hf (le_of_lt hr)
  have hr1 : a.x^2/a.y < 1 := by
    apply (div_lt_iff₀ ha.y_pos).2
    simpa [RateInterior] using hr
  exact lt_min (margin_pos hs) (sub_pos.mpr hr1)

theorem rateTime_bounds {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) :
    0 < rateTime a ∧ rateTime a < 1 := by
  have hm := rateMargin_pos ha hf hr
  have hm1 : rateMargin a ≤ 1-a.x :=
    le_trans (min_le_left _ _) (margin_bounds a).1
  have hx := ha.x_pos
  dsimp [rateTime]
  constructor <;> linarith

theorem rate_contraction_gap {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) :
    0 < contraction (rateTime a) ∧
    1-margin a < contraction (rateTime a) ∧
    a.x^2/a.y < contraction (rateTime a) := by
  have ht := rateTime_bounds ha hf hr
  have hm := rateMargin_pos ha hf hr
  have hlow := contraction_lower ht.1.le
  have hm1 : rateMargin a ≤ margin a := min_le_left _ _
  have hm2 : rateMargin a ≤ 1-a.x^2/a.y := min_le_right _ _
  have hgap : 1-rateMargin a < contraction (rateTime a) := by
    dsimp [rateTime] at hlow ⊢
    linarith
  refine ⟨?_,?_,?_⟩
  · have ht0 := ht.1
    dsimp [contraction]
    positivity
  · linarith
  · linarith

theorem amplified_rate_interior {a : Channel} {c : ℝ}
    (hy : 0 < a.y) (hc : 0 < c) (hr : a.x^2/a.y < c) :
    RateInterior (amplify a c) := by
  have hnum : 0 < a.y*c-a.x^2 := by
    have := (div_lt_iff₀ hy).1 hr
    nlinarith
  have hgap : a.y/c-(a.x/c)^2 = (a.y*c-a.x^2)/(c^2) := by
    field_simp [ne_of_gt hc]
  have hpos : 0 < a.y/c-(a.x/c)^2 := by
    rw [hgap]
    exact div_pos hnum (by positivity)
  exact sub_pos.mp hpos

theorem rateLift_valid {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : Valid (rateLift a) := by
  have ht := rateTime_bounds ha hf hr
  have hg := rate_contraction_gap ha hf hr
  have hs := continuous_is_strict ha hf hr.le
  have ham := (amplified_strict_of_gap hs hg.1 hg.2.1).adm
  exact liftAt_valid ht.1 ht.2 ham

theorem rateLift_compatible {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : RateBlob (rateLift a) := by
  have ht := rateTime_bounds ha hf hr
  have hg := rate_contraction_gap ha hf hr
  have hj := jc_rate ht.1 ht.2
  have ham : RateCompatible (amplify a (contraction (rateTime a))) :=
    (amplified_rate_interior ha.y_pos hg.1 hg.2.2).le
  exact ⟨hj,hj,hj,hj,hj,hj,ham,hj⟩

theorem rateLift_effective {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) (hr : RateInterior a) : effective (rateLift a) = a :=
  liftAt_effective a (ne_of_gt (rate_contraction_gap ha hf hr).1)

theorem continuous_effective_image_iff {a : Channel} (ha : Admissible a)
    (hf : InFamily .K2P a) :
    (∃ b : Blob, Valid b ∧ ContinuousBlob b ∧ effective b = a) ↔ RateInterior a := by
  constructor
  · rintro ⟨b,hb,hc,he⟩
    rw [← he]
    exact effective_rate_strict b hb hc.2
  · intro hr
    refine ⟨rateLift a,rateLift_valid ha hf hr,?_,rateLift_effective ha hf hr⟩
    exact ⟨liftAt_has_family hf (rateTime a),rateLift_compatible ha hf hr⟩

theorem continuous_quartet_image_iff
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily .K2P e) :
    (∃ A B C D : Channel, ∃ n : Blob, Valid n ∧ ContinuousBlob n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      RateInterior e := by
  constructor
  · rintro ⟨A,B,C,D,n,hn,hr,h⟩
    have hs := effective_strict hn
    have heq : e = effective n := internal_unique ha hb hc hd he hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
    rw [heq]
    exact effective_rate_strict n hn hr.2
  · intro hr
    refine ⟨a,b,c,d,rateLift e,rateLift_valid he hf hr,?_,?_⟩
    · exact ⟨liftAt_has_family hf (rateTime e),rateLift_compatible he hf hr⟩
    · intro i j k l
      rw [network_reduction,rateLift_effective he hf hr]

theorem continuous_boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, Valid n ∧ RateBlob n ∧
      (∀ i j k l,
        quartet a b c d continuousBoundary i j k l = network A B C D n i j k l) := by
  rintro ⟨A,B,C,D,n,hn,hr,h⟩
  have hs := effective_strict hn
  have heq : continuousBoundary = effective n :=
    internal_unique ha hb hc hd continuous_boundary_strict.adm hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
  exact continuous_boundary_not_effective n hn hr heq.symm

end RootBlobImage
