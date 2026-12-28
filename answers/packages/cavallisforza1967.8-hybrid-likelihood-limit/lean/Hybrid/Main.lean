module
public import Hybrid.Defs
public noncomputable section
namespace Hybrid
open scoped BigOperators Topology

theorem root_obstruction (u v q w k : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hq : q = k*u^2) (hw : w = k*v^2) (hls : q+w=u+v) :
    HasDerivAt (rootLoss u v q w)
      ((u+v)*(u-v)^2/(u*v*(u^2+v^2))) 0 := by
  have d (x a : ℝ) (hx : 0 < x) :
      HasDerivAt (fun s : ℝ => a/(x+s)+Real.log (x+s)) (1/x-a/x^2) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).const_add x
    have h0 : x+0 ≠ 0 := by simpa using hx.ne'
    convert ((hasDerivAt_const 0 a).div h h0).add (h.log h0) using 1 <;> first | rfl | (simp; ring)
  have eq : rootLoss u v q w = fun s => (q/(u+s)+Real.log (u+s))+(w/(v+s)+Real.log (v+s)) := by
    funext s; unfold rootLoss; ring
  rw [eq]
  convert (d u q hu).add (d v w hv) using 1
  have kk : k=(u+v)/(u^2+v^2) := by
    apply (eq_div_iff (by positivity)).mpr; rw [hq,hw] at hls; linarith
  rw [hq,hw,kk]; field_simp; ring

theorem spatial_root_score (x y z : Fin 2 → ℝ) (u v : ℝ) (hu : 0<u) (hv : 0<v)
    (spatial : ∀ i, (y i-x i)/u + (y i-z i)/v = 0)
    (timeLS : (∑ i, (y i-x i)^2) + (∑ i, (y i-z i)^2) = u+v) :
    HasDerivAt (rootLoss u v (∑ i, (y i-x i)^2) (∑ i, (y i-z i)^2))
      ((u+v)*(u-v)^2/(u*v*(u^2+v^2))) 0 := by
  let k := ∑ i, ((y i-x i)/u)^2
  apply root_obstruction _ _ _ _ k hu hv _ _ timeLS
  · unfold k; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    field_simp [hu.ne']
  · unfold k; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    have h : (y i-x i)/u = -(y i-z i)/v := by simpa only [neg_div] using (eq_neg_of_add_eq_zero_left (spatial i))
    rw [h]; field_simp [hv.ne']

theorem root_stationary_iff (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (u+v)*(u-v)^2/(u*v*(u^2+v^2))=0 ↔ u=v := by
  rw [div_eq_zero_iff]; constructor
  · rintro (h|h)
    · rcases mul_eq_zero.mp h with h|h
      · linarith
      · nlinarith
    · have h0 : 0 < u*v*(u^2+v^2) := by positivity
      linarith
  · intro h; subst v; simp

theorem two_tip_time (q t : ℝ) (hq : 0 < q) (ht : 0 < t) :
    2*q/q + 2*Real.log q ≤ 2*q/t + 2*Real.log t ∧
    (2*q/q + 2*Real.log q = 2*q/t + 2*Real.log t ↔ t=q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq ht)
  rw [Real.log_div hq.ne' ht.ne'] at h
  have eql : 2*q/q=2 := by field_simp
  rw [eql, mul_div_assoc]; constructor
  · linarith
  · constructor
    · intro he; by_contra ne
      have hq1 : q/t ≠ 1 := by intro hh; apply ne; have hh' := (div_eq_iff ht.ne').mp hh; linarith
      have strict := Real.log_lt_sub_one_of_pos (div_pos hq ht) hq1
      rw [Real.log_div hq.ne' ht.ne'] at strict
      linarith
    · rintro rfl; simp [ht.ne']

theorem spatial_gap (t s x y z w : ℝ) (ht : 0 < t) (hs : 1 < s) :
    energy t s x y z w = K s/t +
      2*((x-innerX s)^2+y^2)/t +
      (((x-innerX s)-(z-rootX s))^2+(y-w)^2)/(t*(s-1)) +
      ((z-rootX s)^2+w^2)/(t*s) := by
  have h : 0 < 4*s-1 := by linarith
  have hs' : 0 < s-1 := by linarith
  have hs0 : 0 < s := by linarith
  let H := innerX s
  have h11 : (4*s-1)*H = 11 := by dsimp [H, innerX]; field_simp
  have hK : K s = 14+2*(4*s-1)*H^2 := by
    dsimp [K,H,innerX]; field_simp [h.ne']; ring
  rw [hK]
  unfold energy rootX
  change 2*(x^2+y^2+7)/t + ((x-z)^2+(y-w)^2)/(t*(s-1)) + ((z-11)^2+w^2)/(t*s) = _
  conv_lhs => rw [← h11]
  change _ = (14+2*(4*s-1)*H^2)/t + 2*((x-H)^2+y^2)/t +
    (((x-H)-(z-(2*s-1)*H))^2+(y-w)^2)/(t*(s-1)) + ((z-(2*s-1)*H)^2+w^2)/(t*s)
  field_simp [ht.ne', hs'.ne', hs0.ne']; ring

theorem squared_lengths (s : ℝ) (hs : 1 < s) :
    (innerX s)^2 + (Real.sqrt 7)^2 = terminalQ s ∧
    (innerX s-rootX s)^2 = internalQ s ∧
    (rootX s-11)^2 = lastQ s := by
  have h : 0 < 4*s-1 := by linarith
  constructor
  · simp [terminalQ, Real.sq_sqrt (by norm_num : (0:ℝ)≤7)]
  · have h11 : (4*s-1)*(innerX s) = 11 := by unfold innerX; field_simp
    constructor
    · unfold rootX internalQ; ring
    · unfold rootX lastQ
      conv_lhs => rw [← h11]
      ring

theorem ls_gap (a b i c t T : ℝ) :
    LS a b i c t T = LS a b i c (age a b i c) (rootAge a b i c) +
      2*(t-age a b i c)^2 + ((T-rootAge a b i c)-(t-age a b i c))^2 +
      (T-rootAge a b i c)^2 := by unfold LS age rootAge; ring

theorem update (s : ℝ) (hs : 1 < s) :
    0 < nextAge s ∧ nextRoot s / nextAge s = step s := by
  have hx : 0 < 4*s-1 := by linarith
  have h0 : 0 < s := by linarith
  have hA : nextAge s = (28+8*s*(innerX s)^2)/5 := by
    unfold nextAge age terminalQ internalQ lastQ; ring
  have hP : 0 < 28+8*s*(innerX s)^2 := by positivity
  constructor
  · rw [hA]; positivity
  · rw [hA]; unfold nextRoot rootAge terminalQ internalQ lastQ step innerX
    have hD : 0 < 112*s^2+186*s+7 := by positivity
    field_simp; ring

theorem step_factor (s : ℝ) (hs : 1 < s) :
    step s - 3 = (s-3)*factor s ∧ 0 < factor s ∧ factor s ≤ 4/5 := by
  have h0 : 0 < s := by linarith
  have hd : 0 < 112*s^2+186*s+7 := by positivity
  constructor
  · unfold step factor; field_simp; ring
  constructor
  · apply div_pos (by linarith) hd
  · unfold factor
    apply (div_le_iff₀ hd).mpr
    have h : 0 ≤ (s-1)*(448*s-433) := mul_nonneg (by linarith) (by linarith)
    nlinarith

theorem estimates (s : ℝ) (hs : 1 < s) (n : ℕ) :
    1 < step^[n] s ∧ |step^[n] s-3| ≤ (4/5 : ℝ)^n * |s-3| := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h,hpos,hbd⟩ := step_factor _ ih.1
    constructor
    · by_cases h3 : 3 ≤ step^[n] s
      · have hh := mul_nonneg (sub_nonneg.mpr h3) hpos.le; linarith
      · have hh := mul_le_mul_of_nonpos_left hbd (by linarith : step^[n] s-3 ≤ 0)
        linarith [ih.1]
    · rw [h, abs_mul, abs_of_pos hpos, pow_succ]
      calc
        _ ≤ |step^[n] s-3| *(4/5) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ ≤ ((4/5:ℝ)^n*|s-3|)*(4/5) := mul_le_mul_of_nonneg_right ih.2 (by norm_num)
        _ = _ := by ring

theorem limit_ages (s : ℝ) (hs : 1 < s) :
    Filter.Tendsto (fun n => step^[n] s) Filter.atTop (𝓝 3) ∧
    Filter.Tendsto (fun n => nextAge (step^[n] s)) Filter.atTop (𝓝 (52/5)) ∧
    Filter.Tendsto (fun n => nextRoot (step^[n] s)) Filter.atTop (𝓝 (156/5)) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num : (4/5:ℝ) < 1)
  have h := squeeze_zero (fun n => abs_nonneg (step^[n] s-3)) (fun n => (estimates s hs n).2)
    (by simpa using h0.mul_const |s-3|)
  have hlim : Filter.Tendsto (fun n => step^[n] s) Filter.atTop (𝓝 3) := by
    exact tendsto_iff_dist_tendsto_zero.mpr h
  have hA : ContinuousAt nextAge 3 := by unfold nextAge age terminalQ internalQ lastQ innerX; fun_prop (disch := norm_num)
  have hT : ContinuousAt nextRoot 3 := by unfold nextRoot rootAge terminalQ internalQ lastQ innerX; fun_prop (disch := norm_num)
  exact ⟨hlim, by convert hA.tendsto.comp hlim using 1 <;> first | rfl | norm_num [nextAge, age, terminalQ, internalQ, lastQ, innerX],
    by convert hT.tendsto.comp hlim using 1 <;> first | rfl | norm_num [nextRoot, rootAge, terminalQ, internalQ, lastQ, innerX]⟩

theorem scale_optimum (t s : ℝ) (ht : 0 < t) (hs : 1 < s) :
    valley s ≤ profile t s ∧ (valley s = profile t s ↔ t=fitAge s) := by
  have hden : 0 < 4*s-1 := by linarith
  have ha : 0 < fitAge s := by unfold fitAge K; positivity
  have hq : 0 < fitAge s/t := div_pos ha ht
  have hK : K s = 4*fitAge s := by unfold fitAge; ring
  have gap : profile t s-valley s = 4*(fitAge s/t-1-Real.log (fitAge s/t)) := by
    unfold profile valley; rw [hK, Real.log_div ha.ne' ht.ne']; ring
  have hle := Real.log_le_sub_one_of_pos hq
  constructor
  · linarith
  · constructor
    · intro he
      by_contra ne
      have hq1 : fitAge s/t ≠ 1 := by intro e; exact ne (by
        have := (div_eq_iff ht.ne').mp e; linarith)
      have := Real.log_lt_sub_one_of_pos hq hq1; linarith
    · intro e; subst t; rw [div_self ha.ne', Real.log_one] at gap; linarith

theorem profile_decomposition (t s x y z w : ℝ) (ht : 0 < t) (hs : 1 < s) :
    profile t s ≤ likelihoodLoss t s x y z w ∧
    (profile t s = likelihoodLoss t s x y z w ↔
      x=innerX s ∧ y=0 ∧ z=rootX s ∧ w=0) := by
  have hs0 : 0 < s := by linarith
  have hs' : 0 < s-1 := by linarith
  have a : 0 ≤ 2*((x-innerX s)^2+y^2)/t := by positivity
  have b : 0 ≤ (((x-innerX s)-(z-rootX s))^2+(y-w)^2)/(t*(s-1)) := by positivity
  have c : 0 ≤ ((z-rootX s)^2+w^2)/(t*s) := by positivity
  unfold likelihoodLoss logs profile
  rw [spatial_gap t s x y z w ht hs, Real.log_mul ht.ne' hs'.ne', Real.log_mul ht.ne' hs0.ne']
  constructor
  · linarith
  · constructor
    · intro he
      have aa : 2*((x-innerX s)^2+y^2)/t=0 := by linarith
      have cc : ((z-rootX s)^2+w^2)/(t*s)=0 := by linarith
      have aa' := (div_eq_zero_iff.mp aa).resolve_right ht.ne'
      have cc' := (div_eq_zero_iff.mp cc).resolve_right (mul_pos ht hs0).ne'
      exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg (x-innerX s)],
        by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg (z-rootX s)]⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; ring

theorem valley_slope (s : ℝ) (hs : 1 < s) :
    HasDerivAt valley (poly s/(s*(s-1)*(14*s+57)*(4*s-1))) s := by
  have hs0 : 0 < s := by linarith
  have h4 : 0 < 4*s-1 := by linarith
  have h1 : 0 < s-1 := by linarith
  have h14 : 0 < 14*s+57 := by positivity
  have ea (v : ℝ) (hv : 1<v) : fitAge v = (14*v+57)/(4*v-1) := by
    unfold fitAge K; have hv' : 0 < 4*v-1 := by linarith
    field_simp; ring
  have eq : valley =ᶠ[𝓝 s] (fun v => 4+4*(Real.log (14*v+57)-Real.log (4*v-1))+
      Real.log (v-1)+Real.log v) := by
    filter_upwards [lt_mem_nhds hs] with v hv
    unfold valley; rw [ea v hv, Real.log_div (by linarith) (by linarith)]
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  have dx := hasDerivAt_id s
  have da := ((dx.const_mul 14).add_const 57).log h14.ne'
  have db := ((dx.const_mul 4).sub_const 1).log h4.ne'
  have dc := (dx.sub_const 1).log h1.ne'
  have dd := dx.log hs0.ne'
  convert ((((da.sub db).const_mul 4).const_add 4).add dc).add dd using 1 <;>
    first | rfl | (simp only [id_eq]; unfold poly; field_simp (disch := nlinarith); ring)

theorem peak_ratio :
    ∃ r ∈ Set.Ioo (3:ℝ) 4, poly r=0 ∧
      ∀ s ∈ Set.Icc (3:ℝ) 4, s ≠ r → valley r < valley s := by
  have pc : Continuous poly := by unfold poly; fun_prop
  have pm : StrictMonoOn poly (Set.Icc (3:ℝ) 4) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) pc.continuousOn
    intro z hz
    rw [interior_Icc] at hz
    have dp : HasDerivAt poly (336*z^2-1192*z+640) z := by
      have dz := hasDerivAt_id z
      have a := (dz.pow 3).const_mul 112
      have b := (dz.pow 2).const_mul 596
      have d := (((a.sub b).add (dz.const_mul 640)).add_const 57)
      unfold poly; convert d using 1 <;> first | rfl | (simp only [id_eq]; ring)
    rw [dp.deriv]
    nlinarith [sq_nonneg (z-3), hz.1]
  obtain ⟨r,hr,zero⟩ := intermediate_value_Icc (by norm_num : (3:ℝ)≤4) pc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (poly 3) (poly 4) by norm_num [poly])
  have r3 : 3<r := lt_of_le_of_ne hr.1 (by rintro rfl; norm_num [poly] at zero)
  have r4 : r<4 := lt_of_le_of_ne hr.2 (by rintro rfl; norm_num [poly] at zero)
  have denominator_pos (z : ℝ) (hz : 1 < z) :
      0 < z*(z-1)*(14*z+57)*(4*z-1) := by
    have hz0 : 0 < z := by linarith
    have hz1 : 0 < z-1 := by linarith
    have hz4 : 0 < 4*z-1 := by linarith
    positivity
  have cont (a b : ℝ) (h : 1<a) : ContinuousOn valley (Set.Icc a b) :=
    fun z hz => (valley_slope z (lt_of_lt_of_le h hz.1)).continuousAt.continuousWithinAt
  refine ⟨r,⟨r3,r4⟩,zero,?_⟩
  intro s hs ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · apply (strictAntiOn_of_deriv_neg (convex_Icc s r) (cont s r (by linarith [hs.1])) ?_)
      (Set.left_mem_Icc.mpr lt.le) (Set.right_mem_Icc.mpr lt.le) lt
    intro z hz; rw [interior_Icc] at hz
    have hmem : z ∈ Set.Icc (3:ℝ) 4 := ⟨by linarith [hs.1,hz.1],by linarith [hz.2]⟩
    have hz1 : 1 < z := by linarith [hmem.1]
    have h := pm hmem hr hz.2; rw [zero] at h
    rw [(valley_slope z hz1).deriv]; exact div_neg_of_neg_of_pos h (denominator_pos z hz1)
  · apply (strictMonoOn_of_deriv_pos (convex_Icc r s) (cont r s (by linarith)) ?_)
      (Set.left_mem_Icc.mpr gt.le) (Set.right_mem_Icc.mpr gt.le) gt
    intro z hz; rw [interior_Icc] at hz
    have hmem : z ∈ Set.Icc (3:ℝ) 4 := ⟨by linarith [hz.1],by linarith [hs.2,hz.2]⟩
    have hz1 : 1 < z := by linarith [hmem.1]
    have h := pm hr hmem hz.1; rw [zero] at h
    rw [(valley_slope z hz1).deriv]; exact div_pos h (denominator_pos z hz1)

theorem interior_peak :
    ∃ r ∈ Set.Ioo (3:ℝ) 4, poly r=0 ∧
      ∀ t s x y z w : ℝ, 0<t → s ∈ Set.Icc (3:ℝ) 4 →
      ¬(s=r ∧ t=fitAge r ∧ x=innerX r ∧ y=0 ∧ z=rootX r ∧ w=0) →
      likelihoodLoss (fitAge r) r (innerX r) 0 (rootX r) 0 <
      likelihoodLoss t s x y z w := by
  obtain ⟨r,hr,root,minimal⟩ := peak_ratio
  have r1 : 1 < r := by linarith [hr.1]
  have hrpos : 0 < fitAge r := by
    unfold fitAge K
    have h4 : 0 < 4*r-1 := by linarith
    positivity
  have L0 := ((profile_decomposition (fitAge r) r (innerX r) 0 (rootX r) 0 hrpos r1).2).2
    ⟨rfl,rfl,rfl,rfl⟩
  have a0 := ((scale_optimum (fitAge r) r hrpos r1).2).2 rfl
  refine ⟨r,hr,root,?_⟩
  intro t s x y z w ht hs ne
  have s1 : 1 < s := by linarith [hs.1]
  have p := scale_optimum t s ht s1
  have q := profile_decomposition t s x y z w ht s1
  rw [← L0, ← a0]
  by_cases sr : s=r
  · subst s
    apply lt_of_le_of_ne (p.1.trans q.1)
    intro eq
    have ea : valley r = profile t r := le_antisymm p.1 (by rw [eq]; exact q.1)
    have es : profile t r = likelihoodLoss t r x y z w := by linarith [p.1,q.1]
    exact ne ⟨rfl,p.2.mp ea,q.2.mp es⟩
  · exact (minimal s hs sr).trans_le (p.1.trans q.1)

theorem leaves_peak (r : ℝ) (hr : 3 < r) : step r < r ∧ 3 < step r := by
  obtain ⟨h,hpos,hbd⟩ := step_factor r (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hr.le)
  have h2 := mul_pos (sub_pos.mpr hr) hpos
  constructor <;> linarith

theorem limit_not_stationary :
    HasDerivAt (fun a => profile ((52/5)*Real.exp a) 3) (7/13) 0 := by
  have E := Real.hasDerivAt_exp (0:ℝ)
  have D := E.const_mul (52/5:ℝ)
  have hne : (52/5:ℝ)*Real.exp 0 ≠ 0 := by norm_num
  have d := (((hasDerivAt_const (0:ℝ) (K 3)).div D hne).add ((D.log hne).const_mul 4)).add_const
    (Real.log ((3:ℝ)-1)+Real.log 3)
  convert d using 1 <;> first | (funext a; simp [profile, Pi.add_apply, Pi.div_apply]; ring) |
    (norm_num [K])

theorem weighted_direction {E V : Type} [Fintype E] [Fintype V]
    (B : E → V → ℝ) (v : V → ℝ) (u q : E → ℝ)
    (normal : ∀ j, ∑ e, B e j * ((∑ i, B e i*v i)+u e-q e)/u e^2 = 0) :
    ∑ e, (u e-q e)/u e^2*(∑ i, B e i*v i) =
      -∑ e, ((∑ i, B e i*v i)/u e)^2 := by
  classical
  have H : ∑ e, ((∑ i, B e i*v i)+u e-q e)/u e^2*(∑ i, B e i*v i)=0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i hi
    have h := congrArg (fun x : ℝ => x*v i) (normal i); simp only [Finset.sum_mul,zero_mul] at h
    convert h using 1; apply Finset.sum_congr rfl; intro e he; ring
  have eq (e : E) : ((∑ i, B e i*v i)+u e-q e)/u e^2*(∑ i, B e i*v i) =
      (u e-q e)/u e^2*(∑ i, B e i*v i)+((∑ i, B e i*v i)/u e)^2 := by ring
  simp_rw [eq] at H; rw [Finset.sum_add_distrib] at H; linarith


theorem weighted_stationary_iff {E V : Type} [Fintype E] [Fintype V]
    (B : E → V → ℝ) (u q : E → ℝ) :
    (∀ j, ∑ e, B e j * ((∑ i, B e i*(0:ℝ))+u e-q e)/u e^2 = 0) ↔
    (∀ j, ∑ e, B e j*(u e-q e)/u e^2 = 0) := by simp

theorem weighted_slope {E V : Type} [Fintype E] [Fintype V]
    (B : E → V → ℝ) (v : V → ℝ) (u q : E → ℝ) (hu : ∀ e, 0 < u e)
    (normal : ∀ j, ∑ e, B e j * ((∑ i, B e i*v i)+u e-q e)/u e^2 = 0) :
    let z := fun e => ∑ i, B e i*v i
    HasDerivAt (fun a : ℝ => ∑ e, (q e/(u e+a*z e)+Real.log (u e+a*z e)))
      (-∑ e, (z e/u e)^2) 0 := by
  dsimp only
  rw [← weighted_direction B v u q normal]
  apply HasDerivAt.fun_sum; intro e he
  let z := ∑ i, B e i*v i
  have H := ((hasDerivAt_id (0:ℝ)).mul_const z).const_add (u e)
  have H0 : u e + 0*z ≠ 0 := by simpa using (hu e).ne'
  convert ((hasDerivAt_const (0:ℝ) (q e)).div H H0).add (H.log H0) using 1 <;>
    first | rfl | (simp; dsimp [z]; field_simp [(hu e).ne']; ring)

theorem small_descent {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0) (hneg : d<0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), f a < f 0 := by
  have h := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  filter_upwards [h, self_mem_nhdsWithin] with a ha ha0
  change 0 < a at ha0
  simp only [zero_add, smul_eq_mul] at ha
  have : 0 < a⁻¹ := inv_pos.mpr ha0
  nlinarith

end Hybrid
