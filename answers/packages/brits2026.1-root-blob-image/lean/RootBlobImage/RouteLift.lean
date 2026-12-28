module

public import RootBlobImage.RouteRate

@[expose] public section
namespace RootBlobImage

private theorem decay_face {k t : ℝ} (hk : k < 0) (ht : 0 < t) :
    accepted .K2P (face (Real.exp (k*t))) ∧ RateCompatible (face (Real.exp (k*t))) := by
  let u := Real.exp (k*t)
  have h : 0 < u := Real.exp_pos _
  have h' : u < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hk ht)
  have h₂ : u^2 < 1 := by nlinarith
  have h₃ := sq_nonneg (1-u)
  change accepted .K2P (face u) ∧ RateCompatible (face u)
  refine ⟨⟨⟨h,h',pow_pos h _,h₂,h,h',?_,?_,?_⟩,rfl⟩,le_rfl⟩ <;>
    dsimp only [p1,p2,p3,face] <;> linarith

private theorem decay_add (k t u : ℝ) :
    mul (face (Real.exp (k*t))) (face (Real.exp (k*u))) =
      face (Real.exp (k*(t+u))) := by
  rw [mul_add,Real.exp_add]
  exact Channel.ext rfl (mul_pow _ _ _).symm rfl

private theorem bary_const {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∑ i, w i = 1) (s : I → Channel) (a : Channel) (h : ∀ i, s i = a) :
    bary w s = a := by
  rw [show s = fun _ => a from funext h]
  simp [bary,← Finset.sum_mul,hw]

theorem k2_face_lift {I E : Type*} [Fintype I] (R : RouteData I E)
    (h : levelLengths R) (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    ∃ c, k2Legal c ∧ combined R c = face u := by
  obtain ⟨l,r,d,hl,hr,hd,hlen⟩ := h
  let k := Real.log u
  have hk : k < 0 := Real.log_neg hu hu'
  let m := fun t => face (Real.exp (k*t))
  let c : Assignment E := ⟨m l,m r,fun e => m (d e)⟩
  obtain ⟨la,lb⟩ := decay_face hk hl
  obtain ⟨ra,rb⟩ := decay_face hk hr
  refine ⟨c,⟨⟨la,ra,fun i => (decay_face hk (hd i)).1⟩,lb,rb,
    fun i => (decay_face hk (hd i)).2⟩,?_⟩
  have aux : ∀ p, serial c.internal c.right p = m (lengthSum d p + r) := by
    intro p
    induction p with
    | nil => simp [serial,lengthSum,c]
    | cons i p ih =>
      rw [serial,ih]
      simp only [lengthSum, List.map_cons, List.sum_cons, add_assoc]
      exact decay_add _ _ _
  apply bary_const _ R.total
  intro i
  rw [routeValue,aux]
  change mul (m l) (m _) = _
  dsimp only [m]
  rw [decay_add,hlen,mul_one,Real.exp_log hu]

theorem k2_open_lift {I E : Type*} [Fintype I] (R : RouteData I E)
    (a : Channel) (ha : accepted .K2P a) (hi : RateInterior a) :
    ∃ c, k2Legal c ∧ combined R c = a := by
  let len := fun i => (R.path i).length + 1
  let n := Finset.univ.sup len
  let t := 1 - rateMargin a / (2 * ((n : ℝ) + 1))
  have hm := rateMargin_pos ha.1 ha.2 hi
  have hm' : rateMargin a < 1 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (margin_bounds a).1) (by linarith [ha.1.x_pos])
  have hp : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have ht : 0 < t := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have ht' : t < 1 := sub_lt_self _ (div_pos hm hp)
  have hm₁ : (n : ℝ) * (1-t) < rateMargin a := by
    dsimp only [t]
    rw [sub_sub_cancel, ← mul_div_assoc]
    apply (div_lt_iff₀ hp).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm.le]
  let d := pathCoefficient R.weight len t
  have hmax : ∀ i, len i ≤ n := fun i => Finset.le_sup (f := len) (Finset.mem_univ i)
  have hgap : 1 - rateMargin a < d := lt_of_lt_of_le
    (sub_lt_sub_left hm₁ _) (path_coefficient_lower R.weight len n
      (fun i => (R.positive i).le) R.total hmax ht.le ht'.le)
  have hd : 0 < d := by linarith
  have hgap' : 1 - margin a < d :=
    lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hgap
  have hr : a.x^2 / a.y < d := by
    have hle : rateMargin a ≤ 1 - a.x^2/a.y := min_le_right _ _
    linarith
  have hs := continuous_is_strict ha.1 ha.2 (le_of_lt hi)
  let b := amplify a d
  have hb : accepted .K2P b :=
    ⟨(amplified_strict_of_gap hs hd hgap').adm,amplify_in_family ha.2 _⟩
  have hbr : RateCompatible b := le_of_lt (amplified_rate_interior ha.1.y_pos hd hr)
  have htj : accepted .K2P (jc t) := ⟨(jc_strict ht ht').adm, jc_in_family _ _⟩
  have htr := jc_rate ht ht'
  refine ⟨⟨b,jc t,fun _ => jc t⟩, ⟨⟨hb,htj,fun _ => htj⟩,hbr,htr,fun _ => htr⟩,?_⟩
  apply Eq.trans _ (path_mixture_inverse R.weight len t a hd.ne')
  simp only [combined,bary,routeValue,serial_uniform]
  rfl

theorem k2_route_image {I E : Type*} [Fintype I] (R : RouteData I E) (a : Channel) :
    (∃ c, k2Legal c ∧ combined R c = a) ↔
    accepted .K2P a ∧ RateCompatible a ∧ (RateInterior a ∨ levelLengths R) := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    have hs := combined_strict R c .K2P hc.1
    exact ⟨⟨hs.1.adm,hs.2⟩,gap_condition R c hc⟩
  · rintro ⟨ha,hr,h⟩
    rcases (show a.x^2 ≤ a.y from hr).eq_or_lt with he | hi
    · have hl := h.resolve_left (not_lt.mpr he.ge)
      have hf : face a.x = a := Channel.ext rfl he ha.2
      exact hf ▸ k2_face_lift R hl a.x ha.1.x_pos ha.1.x_lt
    · exact k2_open_lift R a ha hi

end RootBlobImage
