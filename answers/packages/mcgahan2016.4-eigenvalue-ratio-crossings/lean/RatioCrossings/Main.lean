import RatioCrossings.Elasticity

noncomputable section
open Set Filter
open scoped Topology
namespace RatioCrossings

lemma lhs_elasticity {a b B : ℝ} (h : Admissible a b) (hB : 1<B)
    {x : ℝ} (hx : 0<x) :
    lhs a b B x = elasticity a b x/elasticity a b (B*x)-1 := by
  have hB0 : 0<B := by linarith
  dsimp [lhs, elasticity]
  field_simp [ne_of_gt hx, ne_of_gt hB0, ne_of_gt (transport_pos h hx),
    ne_of_gt (transport_pos h (mul_pos hB0 hx)), ne_of_gt (speed_pos h (B*x))]

lemma rhs_identity {a b B : ℝ} (h : Admissible a b) (hB : 1<B)
    {x : ℝ} (hx : 0<x) : rhs a b B x=-(B-1)*lhs a b B x := by
  have hB0 : 0<B := by linarith
  dsimp [rhs, lhs]
  field_simp [ne_of_gt hB0, ne_of_gt (transport_pos h hx), ne_of_gt (speed_pos h (B*x))]
  ring

/-- McGahan's positive-axis one-crossing assertion, including the strict sign pattern. -/
theorem single_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧ lhs a b B c=0 ∧
      (∀ x, 0<x → x<c → lhs a b B x<0) ∧
      (∀ x, c<x → 0<lhs a b B x) := by
  obtain ⟨p, hp⟩ := elasticity_unimodal h
  have hc : ContinuousOn (elasticity a b) (Ioi 0) :=
    fun x hx => (elasticity_hasDerivAt h hx).continuousAt.continuousWithinAt
  obtain ⟨c, hpc, hcp, he, hl, hr⟩ := dilation_crossing_with_signs hp hc hB
  have hB0 : 0<B := by linarith
  have hc0 : 0<c := lt_trans (div_pos hp.1 hB0) hpc
  have hEpos (x : ℝ) (hx : 0<x) : 0<elasticity a b (B*x) :=
    lt_trans zero_lt_one (elasticity_gt_one h (mul_pos hB0 hx))
  refine ⟨c, hc0, ?_, ?_, ?_⟩
  · rw [lhs_elasticity h hB hc0, he, div_self (ne_of_gt (hEpos c hc0)), sub_self]
  · intro x hx hxc
    rw [lhs_elasticity h hB hx]
    exact sub_neg.mpr ((div_lt_one (hEpos x hx)).mpr (hl x hx hxc))
  · intro x hcx
    have hx := lt_trans hc0 hcx
    rw [lhs_elasticity h hB hx]
    exact sub_pos.mpr ((one_lt_div (hEpos x hx)).mpr (hr x hcx))

theorem exactly_one_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃! x, 0<x ∧ lhs a b B x=0 := by
  obtain ⟨c, hc, he, hl, hr⟩ := single_crossing h hB
  refine ⟨c, ⟨hc, he⟩, ?_⟩
  intro x hx
  rcases lt_trichotomy x c with hxc | heq | hcx
  · have hh := hl x hx.1 hxc
    rw [hx.2] at hh
    exact False.elim (lt_irrefl _ hh)
  · exact heq
  · have hh := hr x hcx
    rw [hx.2] at hh
    exact False.elim (lt_irrefl _ hh)

theorem rhs_exactly_one_crossing {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃! x, 0<x ∧ rhs a b B x=0 := by
  obtain ⟨c, hc, hu⟩ := exactly_one_crossing h hB
  have hnon : -(B-1)≠0 := by linarith
  refine ⟨c, ⟨hc.1, ?_⟩, ?_⟩
  · rw [rhs_identity h hB hc.1, hc.2, mul_zero]
  · intro x hx
    apply hu x
    refine ⟨hx.1, ?_⟩
    rw [rhs_identity h hB hx.1] at hx
    exact (mul_eq_zero.mp hx.2).resolve_left hnon

lemma ratio_hasDerivAt {a b B : ℝ} (h : Admissible a b) (hB : 1<B)
    {x : ℝ} (hx : 0<x) :
    HasDerivAt (ratio a b B)
      ((speed a b x*transport a b (B*x)-transport a b x*(speed a b (B*x)*B)) /
        (transport a b (B*x))^2) x := by
  have hB0 : 0<B := by linarith
  convert (hasDerivAt_transport h x).div
    ((hasDerivAt_transport h (B*x)).comp x ((hasDerivAt_id x).const_mul B))
    (ne_of_gt (transport_pos h (mul_pos hB0 hx))) using 1
  · rfl
  · simp only [Function.comp_def, mul_one]

lemma ratio_derivative_factor {a b B : ℝ} (h : Admissible a b) (hB : 1<B)
    {x : ℝ} (hx : 0<x) :
    deriv (ratio a b B) x =
      (B*transport a b x*speed a b (B*x)/(transport a b (B*x))^2)*lhs a b B x := by
  rw [(ratio_hasDerivAt h hB hx).deriv]
  have hB0 : 0<B := by linarith
  dsimp [lhs]
  field_simp [ne_of_gt hB0, ne_of_gt (transport_pos h hx),
    ne_of_gt (transport_pos h (mul_pos hB0 hx)), ne_of_gt (speed_pos h (B*x))]

/-- The ratio has one strict valley and no other critical point. -/
theorem ratio_valley {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧ StrictAntiOn (ratio a b B) (Ioc 0 c) ∧
      StrictMonoOn (ratio a b B) (Ici c) := by
  obtain ⟨c, hc, _, hl, hr⟩ := single_crossing h hB
  have hB0 : 0<B := by linarith
  have hfactor (x : ℝ) (hx : 0<x) :
      0<B*transport a b x*speed a b (B*x)/(transport a b (B*x))^2 := by
    exact div_pos (mul_pos (mul_pos hB0 (transport_pos h hx)) (speed_pos h (B*x)))
      (sq_pos_of_pos (transport_pos h (mul_pos hB0 hx)))
  refine ⟨c, hc, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioc 0 c)
      (fun x hx => (ratio_hasDerivAt h hB hx.1).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : 0<x ∧ x<c := by simpa using hx
    rw [ratio_derivative_factor h hB hx'.1]
    exact mul_neg_of_pos_of_neg (hfactor x hx'.1) (hl x hx'.1 hx'.2)
  · apply strictMonoOn_of_deriv_pos (convex_Ici c)
      (fun x hx => (ratio_hasDerivAt h hB (lt_of_lt_of_le hc hx)).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : c<x := by simpa using hx
    rw [ratio_derivative_factor h hB (lt_trans hc hx')]
    exact mul_pos (hfactor x (lt_trans hc hx')) (hr x hx')

/-- Every horizontal line meets the positive-axis ratio graph at most twice. -/
theorem ratio_no_three_equal_levels {a b B x y z : ℝ}
    (h : Admissible a b) (hB : 1<B) (hx : 0<x) (hxy : x<y) (hyz : y<z)
    (hlevel : ratio a b B x=ratio a b B y) : ratio a b B y≠ratio a b B z := by
  obtain ⟨c, _, hl, hr⟩ := ratio_valley h hB
  exact no_three_equal_levels hl hr hx hxy hyz hlevel

/-- The related asymptote question has limit zero for both derivative-numerator functions. -/
theorem lhs_rhs_limit {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    Tendsto (lhs a b B) atTop (𝓝 0) ∧ Tendsto (rhs a b B) atTop (𝓝 0) := by
  have hB0 : 0<B := by linarith
  have hEl := elasticity_limit h
  have hEr := hEl.comp (tendsto_id.const_mul_atTop hB0)
  have hlim := (hEl.div hEr (by norm_num : (1:ℝ)≠0)).sub_const 1
  have hL : Tendsto (lhs a b B) atTop (𝓝 0) := by
    have heq : (fun x => elasticity a b x/elasticity a b (B*x)-1) =ᶠ[atTop] lhs a b B := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact (lhs_elasticity h hB hx).symm
    simpa using hlim.congr' heq
  refine ⟨hL, ?_⟩
  have hR := hL.const_mul (-(B-1))
  have heq : (fun x => -(B-1)*lhs a b B x) =ᶠ[atTop] rhs a b B := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (rhs_identity h hB hx).symm
  simpa using hR.congr' heq


lemma transport_div_strictMono {a b : ℝ} (h : Admissible a b) :
    StrictMonoOn (fun x => transport a b x/x) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0<x) :
      HasDerivAt (fun t => transport a b t/t) (defect a b x/x^2) x := by
    convert (hasDerivAt_transport h x).div (hasDerivAt_id x) (ne_of_gt hx) using 1
    · rfl
    · simp only [defect, id_eq, mul_one]
      ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0<x := by simpa using hx
  rw [(hd x hx').deriv]
  exact div_pos (defect_positive h hx') (sq_pos_of_pos hx')

/-- The entire ratio graph lies strictly below its common endpoint limit. -/
theorem ratio_below_endpoint {a b B : ℝ} (h : Admissible a b) (hB : 1<B)
    {x : ℝ} (hx : 0<x) : 0<ratio a b B x ∧ ratio a b B x<1/B := by
  have hB0 : 0<B := by linarith
  have hxBx : x<B*x := by nlinarith
  have hm : transport a b x / x < transport a b (B*x) / (B*x) :=
    transport_div_strictMono h hx (mul_pos hB0 hx) hxBx
  have hm' := (div_lt_div_iff₀ hx (mul_pos hB0 hx)).mp hm
  have hcross : B*transport a b x<transport a b (B*x) := by
    apply (mul_lt_mul_iff_left₀ hx).mp
    calc
      _ = transport a b x * (B*x) := by ring
      _ < _ := hm'
  constructor
  · exact div_pos (transport_pos h hx) (transport_pos h (mul_pos hB0 hx))
  · apply (div_lt_div_iff₀ (transport_pos h (mul_pos hB0 hx)) hB0).mpr
    simpa only [one_mul, mul_comm] using hcross

lemma ratio_limit_from_transport {a b B k : ℝ} {l : Filter ℝ}
    (h : Admissible a b) (hB : 1<B) (hk : k≠0)
    (hx : ∀ᶠ x in l, 0<x)
    (hf : Tendsto (fun x => transport a b x/x) l (𝓝 k))
    (hg : Tendsto (fun x => transport a b (B*x)/(B*x)) l (𝓝 k)) :
    Tendsto (ratio a b B) l (𝓝 (1/B)) := by
  have hB0 : 0<B := by linarith
  have hv : k/(B*k)=1/B := by field_simp [hk, ne_of_gt hB0]
  have hh := hf.div (hg.const_mul B) (mul_ne_zero (ne_of_gt hB0) hk)
  rw [hv] at hh
  apply hh.congr'
  filter_upwards [hx] with x hx0
  dsimp [ratio]
  field_simp [ne_of_gt hx0, ne_of_gt hB0,
    ne_of_gt (transport_pos h (mul_pos hB0 hx0))]

/-- Both positive-axis endpoint limits of the ratio are exactly 1/B. -/
theorem ratio_endpoint_limits {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    Tendsto (ratio a b B) (𝓝[>] 0) (𝓝 (1/B)) ∧
      Tendsto (ratio a b B) atTop (𝓝 (1/B)) := by
  have hB0 : 0<B := by linarith
  have hs : Tendsto (fun x => transport a b x/x) (𝓝[>] 0) (𝓝 1) := by
    simpa [transport_zero h, speed_zero h, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hasDerivAt_transport h 0).tendsto_slope_zero_right
  have hscale : Tendsto (fun x : ℝ => B*x) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun x : ℝ => B*x) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hcont.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hB0 hx
  constructor
  · exact ratio_limit_from_transport h hB one_ne_zero self_mem_nhdsWithin hs (hs.comp hscale)
  · have hc : asymptoticSlope a b≠0 := by
      dsimp [asymptoticSlope]
      exact ne_of_gt (div_pos (by linarith [(admissible_bounds h).1]) (admissible_bounds h).2.2.2)
    exact ratio_limit_from_transport h hB hc (eventually_gt_atTop 0)
      (transport_div_limit h) ((transport_div_limit h).comp (tendsto_id.const_mul_atTop hB0))


/-- Complete positive-axis level fibres: zero, one, or exactly two points. -/
theorem ratio_level_fibres {a b B : ℝ} (h : Admissible a b) (hB : 1<B) :
    ∃ c, 0<c ∧
      (∀ x : ℝ, 0<x → ratio a b B c≤ratio a b B x ∧
        (ratio a b B x=ratio a b B c ↔ x=c)) ∧
      (∀ C : ℝ, ratio a b B c<C → C<1/B →
        ∃ l r : ℝ, 0<l ∧ l<c ∧ c<r ∧ ratio a b B l=C ∧ ratio a b B r=C ∧
          (∀ x : ℝ, 0<x → (ratio a b B x=C ↔ x=l ∨ x=r))) ∧
      (∀ C : ℝ, (C<ratio a b B c ∨ 1/B≤C) →
        ∀ x : ℝ, 0<x → ratio a b B x≠C) := by
  obtain ⟨c, hc, hl, hr⟩ := ratio_valley h hB
  obtain ⟨h0, hinfty⟩ := ratio_endpoint_limits h hB
  refine ⟨c, hc, ?_⟩
  exact valley_level_fibres hc
    (fun x hx => (ratio_hasDerivAt h hB hx).continuousAt.continuousWithinAt)
    hl hr h0 hinfty (fun x hx => (ratio_below_endpoint h hB hx).2)

end RatioCrossings
