module
public import HigherYule.Defs
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Algebra.Order.Floor

public noncomputable section
namespace HigherYule
open Set Filter MeasureTheory
open scoped Topology BigOperators Interval ContDiff

theorem mean_snoc (rs : List ℝ) (b : ℝ) : mean (rs ++ [b]) = extend b (mean rs) := by
  simp [mean, List.foldl_append]

theorem initial (rs : List ℝ) : mean rs 0 = 1 := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs b ih => simpa [mean_snoc, extend] using ih

/-- Differentiate the exponential integrating factor and its continuous primitive. -/
private theorem extend_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (b t : ℝ) :
    HasDerivAt (extend b f) (deriv f t + b*extend b f t) t := by
  let F := fun u : ℝ => Real.exp (-b*u) * f u
  have hc : Continuous F := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf.continuous
  have hI := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hE : HasDerivAt (fun x : ℝ => Real.exp (b*x)) (Real.exp (b*t)*b) t := by
    convert ((hasDerivAt_id t).const_mul b).exp using 1 <;> simp [mul_comm]
  convert (hf t).hasDerivAt.add ((hE.const_mul b).mul hI) using 1
  · funext u
    simp [extend, F, mul_comm]
  · dsimp [extend,F]
    rw [show -b*t = -(b*t) by ring, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    <;> ring

private theorem smooth (rs : List ℝ) : Differentiable ℝ (mean rs) := by
  induction rs using List.reverseRecOn with
  | nil => exact differentiable_const _
  | append_singleton rs b ih =>
    rw [mean_snoc]
    exact fun t => (extend_deriv ih b t).differentiableAt

theorem drift (rs : List ℝ) (b t : ℝ) :
    deriv (mean (rs ++ [b])) t = deriv (mean rs) t + b * mean (rs ++ [b]) t := by
  simpa only [mean_snoc] using (extend_deriv (smooth rs) b t).deriv

private theorem linear_ode_unique (a : ℝ) (forcing y v : ℝ → ℝ)
    (hy : ∀ t, HasDerivAt y (forcing t + a*y t) t)
    (hv : ∀ t, HasDerivAt v (forcing t + a*v t) t)
    (h0 : y 0 = v 0) : y = v := by
  let z := fun t => Real.exp (-a*t) * (y t-v t)
  have hz (t : ℝ) : HasDerivAt z 0 t := by
    convert ((((hasDerivAt_id t).const_mul (-a)).exp).mul ((hy t).sub (hv t))) using 1 <;>
      (try funext u) <;> dsimp [z] <;> ring
  funext t
  have he := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt) (fun u => (hz u).deriv) t 0
  dsimp [z] at he
  rw [h0] at he
  simp only [sub_self, mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _))

/-- Replacement route for permutation symmetry: commute the original rank-extension
operators by solving their first-order equations; no Laplace uniqueness is assumed. -/
private theorem extend_comm (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a b : ℝ) :
    extend a (extend b f) = extend b (extend a f) := by
  have hpartial (a b : ℝ) (hab : a ≠ b) :
      extend a (extend b f) = fun t => (a*extend a f t-b*extend b f t)/(a-b) := by
    let H := fun t => (a*extend a f t-b*extend b f t)/(a-b)
    have hn : a-b ≠ 0 := sub_ne_zero.mpr hab
    have hv (t : ℝ) : HasDerivAt H (deriv (extend b f) t+a*H t) t := by
      convert (((extend_deriv hf a t).const_mul a).sub ((extend_deriv hf b t).const_mul b)).div_const (a-b) using 1
      rw [(extend_deriv hf b t).deriv]
      dsimp [H]
      field_simp [hn]
      <;> ring
    apply linear_ode_unique a (deriv (extend b f)) _ H
      (fun t => extend_deriv (fun u => (extend_deriv hf b u).differentiableAt) a t) hv
    simp only [extend, intervalIntegral.integral_same, mul_zero, add_zero, H]
    field_simp [hn]
    <;> ring
  by_cases hab : a = b
  · subst b
    rfl
  · rw [hpartial a b hab, hpartial b a (Ne.symm hab)]
    funext t
    field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr (Ne.symm hab)]
    ring

private theorem mean_perm_global {rs qs : List ℝ} (hp : rs.Perm qs) : mean rs = mean qs := by
  have hfold : ∀ (f : ℝ → ℝ), Differentiable ℝ f →
      rs.foldl (fun g b => extend b g) f = qs.foldl (fun g b => extend b g) f := by
    induction hp with
    | nil => intro f hf; rfl
    | cons a hp ih =>
      intro f hf
      exact ih (extend a f) (fun t => (extend_deriv hf a t).differentiableAt)
    | swap a b l =>
      intro f hf
      simp only [List.foldl_cons]
      rw [extend_comm f hf]
    | trans hp hq ih1 ih2 =>
      intro f hf
      exact (ih1 f hf).trans (ih2 f hf)
  exact hfold (fun _ => 1) (differentiable_const _)

/-- Proof-route replacement: the rank extensions commute by first-order integrating-factor uniqueness. The prior manuscript invoked general Laplace uniqueness; that theorem is not assumed or formalized here. -/
theorem perm_mean {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) (hp : rs.Perm qs) :
    ∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t := by
  intro t ht
  exact congrFun (mean_perm_global hp) t

private theorem smooth_order (rs : List ℝ) (n : ℕ) : ContDiff ℝ n (mean rs) := by
  induction rs using List.reverseRecOn generalizing n with
  | nil => exact contDiff_const
  | append_singleton rs b ih =>
    induction n with
    | zero => exact contDiff_zero.mpr (smooth _).continuous
    | succ n ihn =>
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨smooth _, ?_, ?_⟩
      · intro h
        simp at h
      · have hd : deriv (mean (rs++[b])) = fun t => deriv (mean rs) t + b * mean (rs++[b]) t :=
          funext (drift rs b)
        rw [hd]
        exact ((contDiff_succ_iff_deriv (n := (n : ℕ∞ω))).mp
          (by simpa only [Nat.cast_add, Nat.cast_one] using ih (n+1))).2.2.add (contDiff_const.mul ihn)


/-- Leibniz differentiation of the ratio integral from manuscript Theorem 2.
The endpoint term is positive and the interior derivative is nonnegative. -/
private theorem quotient_increase (rs : List ℝ) {b : ℝ} (hb : 0 < b)
    (hpos : ∀ t ∈ Ici (0:ℝ), 0 < mean rs t ∧ 0 < growth rs t)
    (hdec : AntitoneOn (growth rs) (Ici 0)) :
    let Q := fun t => mean (rs++[b]) t / mean rs t
    (∀ t ∈ Ici (0:ℝ), 0 < Q t ∧ 0 < deriv Q t) ∧ StrictMonoOn Q (Ici 0) := by
  let f := mean rs
  let Q := fun t => mean (rs++[b]) t / f t
  have hc : Continuous f := (smooth rs).continuous
  have hc2 := smooth_order rs 2
  change ContDiff ℝ (1+1 : ℕ∞ω) f at hc2
  have hdcont : Continuous (deriv f) := (hc2.deriv').continuous
  have hmain : ∀ t ∈ Ici (0:ℝ), 0 < Q t ∧ 0 < deriv Q t := by
    intro t ht
    let a := growth rs t
    let k := fun u : ℝ => Real.exp (-b*u) * f u
    let v := fun u : ℝ => Real.exp (-b*u) * (deriv f u - b * f u)
    let I := ∫ u in (0:ℝ)..t, k u
    let J := ∫ u in (0:ℝ)..t, Real.exp (-b*u) * (deriv f u - a * f u)
    have hk : Continuous k := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
    have hv : Continuous v := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hdcont.sub (continuous_const.mul hc))
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg ht fun u hu =>
      mul_nonneg (Real.exp_pos _).le (hpos u hu.1).1.le
    have hy : 0 < mean (rs++[b]) t := by
      rw [mean_snoc]
      change 0 < f t + b * Real.exp (b*t) * I
      exact add_pos_of_pos_of_nonneg (hpos t ht).1 (mul_nonneg (mul_pos hb (Real.exp_pos _)).le hI)
    have hJ : 0 ≤ J := by
      apply intervalIntegral.integral_nonneg ht
      intro u hu
      apply mul_nonneg (Real.exp_pos _).le
      have hg := hdec hu.1 ht hu.2
      change a ≤ deriv f u / f u at hg
      exact sub_nonneg.mpr ((le_div_iff₀ (hpos u hu.1).1).mp hg)
    have hFTC : (∫ u in (0:ℝ)..t, v u) = Real.exp (-b*t)*f t - f 0 := by
      have hd (u : ℝ) : HasDerivAt k (v u) u := by
        convert (((hasDerivAt_id u).const_mul (-b)).exp).mul ((smooth rs u).hasDerivAt) using 1 <;>
          (try funext x) <;> dsimp [k, v, f] <;> ring
      simpa [k] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hv.intervalIntegrable 0 t)
    have hJeq : J = (Real.exp (-b*t)*f t - f 0) - (a-b)*I := by
      calc
        J = ∫ u in (0:ℝ)..t, v u - (a-b)*k u := by
          apply intervalIntegral.integral_congr
          intro u hu
          dsimp [v, k]
          ring
        _ = _ := by rw [intervalIntegral.integral_sub (f := v) (g := fun u => (a-b)*k u)
          (hv.intervalIntegrable 0 t) ((continuous_const.mul hk).intervalIntegrable 0 t),
          intervalIntegral.integral_const_mul, hFTC]
    have hp : 0 < Real.exp (-b*t)*f t + (b-a)*I := by
      linarith [(hpos 0 (by simp)).1]
    have hdiff := ((smooth (rs++[b]) t).hasDerivAt).div ((smooth rs t).hasDerivAt) (hpos t ht).1.ne'
    change HasDerivAt Q _ t at hdiff
    have hder : deriv f t = a * f t := by
      dsimp [a, growth, f]
      field_simp [(hpos t ht).1.ne']
    have hform : deriv Q t = b * Real.exp (b*t) / f t *
        (Real.exp (-b*t)*f t + (b-a)*I) := by
      rw [hdiff.deriv, drift]
      change ( (deriv f t + b * mean (rs++[b]) t) * f t -
        mean (rs++[b]) t * deriv f t) / f t ^ 2 = _
      rw [hder, mean_snoc]
      change ((a*f t + b * (f t+b*Real.exp (b*t)*I))*f t -
        (f t+b*Real.exp (b*t)*I)*(a*f t))/f t^2 = _
      rw [show -b*t = -(b*t) by ring, Real.exp_neg]
      field_simp [(hpos t ht).1.ne', Real.exp_ne_zero]
      ring
    exact ⟨div_pos hy (hpos t ht).1, by rw [hform]; exact mul_pos (div_pos (mul_pos hb (Real.exp_pos _)) (hpos t ht).1) hp⟩
  refine ⟨hmain, strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_⟩
  · exact (smooth _).continuous.continuousOn.div hc.continuousOn fun t ht => (hpos t ht).1.ne'
  · intro t ht
    exact (hmain t (interior_subset ht)).2

private theorem extension_growth (rs : List ℝ) {b : ℝ} (hb : 0 < b)
    (hpos : ∀ t ∈ Ici (0:ℝ), 0 < mean rs t ∧ 0 < growth rs t)
    (hdec : AntitoneOn (growth rs) (Ici 0)) :
    (∀ t ∈ Ici (0:ℝ), growth rs t < growth (rs++[b]) t) ∧
    StrictAntiOn (growth (rs++[b])) (Ici 0) ∧
    (∀ h t : ℝ, 0 < h → 0 ≤ t → window rs h t < window (rs++[b]) h t) := by
  let Q := fun t => mean (rs++[b]) t / mean rs t
  obtain ⟨hQ,hm⟩ := quotient_increase rs hb hpos hdec
  have hy (t : ℝ) (ht : 0 ≤ t) : 0 < mean (rs++[b]) t :=
    (div_pos_iff.mp (hQ t ht).1).elim And.left (fun h => (not_lt_of_ge (hpos t ht).1.le h.2).elim)
  have ratio (t : ℝ) (ht : 0 ≤ t) : growth (rs++[b]) t = b + growth rs t/Q t := by
    simp only [growth,Q,drift]
    field_simp [(hy t ht).ne', (hpos t ht).1.ne']
    <;> ring
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hf := (hpos t ht).1
    have hd := (smooth (rs++[b]) t).hasDerivAt.div (smooth rs t).hasDerivAt hf.ne'
    have hp := (hQ t ht).2
    change HasDerivAt (fun x => mean (rs++[b]) x / mean rs x) _ t at hd
    rw [hd.deriv] at hp
    have hn := (div_pos_iff_of_pos_right (sq_pos_of_pos hf)).mp hp
    unfold growth
    exact (div_lt_div_iff₀ hf (hy t ht)).mpr (by linarith)
  · intro t ht u hu htu
    rw [ratio t ht,ratio u hu]
    exact add_lt_add_right
      ((div_le_div_of_nonneg_right (hdec ht hu htu.le) (hQ u hu).1.le).trans_lt
        (div_lt_div_of_pos_left (hpos t ht).2 (hQ t ht).1 (hm ht hu htu))) b
  · intro h t hh ht
    have hth : 0 ≤ t+h := by linarith
    have hlt := hm ht hth (lt_add_of_pos_right t hh)
    change mean (rs++[b]) t / mean rs t < mean (rs++[b]) (t+h) / mean rs (t+h) at hlt
    unfold window
    apply (div_lt_div_iff₀ (hpos t ht).1 (hy t ht)).mpr
    linarith [(div_lt_div_iff₀ (hpos t ht).1 (hpos (t+h) hth).1).mp hlt]

theorem one_clock (b t : ℝ) : mean [b] t = Real.exp (b*t) ∧ growth [b] t = b := by
  have he : mean [b] = fun u => Real.exp (b*u) := by
    funext u
    change extend b (fun _ => 1) u = _
    have hc := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp) (a := (0:ℝ)) (b := u) (-b)
    simp [integral_exp, neg_mul, Real.exp_neg] at hc
    simp only [extend, mul_one, neg_mul, Real.exp_neg]
    have hcancel := mul_inv_cancel₀ (Real.exp_ne_zero (b*u))
    linear_combination -Real.exp (b*u)*hc - hcancel
  refine ⟨congrFun he t, ?_⟩
  unfold growth
  rw [he]
  have hder : HasDerivAt (fun u : ℝ => Real.exp (b*u)) (Real.exp (b*t)*b) t := by
    convert ((hasDerivAt_id t).const_mul b).exp using 1 <;> simp [mul_comm]
  rw [hder.deriv]
  field_simp [Real.exp_ne_zero]

private theorem mean_positive (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b)
    (t : ℝ) (ht : 0 ≤ t) : 0 < mean rs t := by
  induction rs using List.reverseRecOn generalizing t with
  | nil => norm_num [mean]
  | append_singleton rs b ih =>
    have hb : 0 < b := hrs b (by simp)
    have hp : ∀ u, 0 ≤ u → 0 < mean rs u := fun u hu =>
      ih (fun a ha => hrs a (List.mem_append_left _ ha)) u hu
    have hI : 0 ≤ ∫ u in (0:ℝ)..t, Real.exp (-b*u)*mean rs u :=
      intervalIntegral.integral_nonneg ht fun u hu => mul_nonneg (Real.exp_pos _).le (hp u hu.1).le
    rw [mean_snoc]
    exact add_pos_of_pos_of_nonneg (hp t ht) (mul_nonneg (mul_pos hb (Real.exp_pos _)).le hI)

private theorem hierarchy_properties (rs : List ℝ) (hr : Positive rs) :
    (∀ t ∈ Ici (0:ℝ), 0 < mean rs t ∧ 0 < growth rs t) ∧
      AntitoneOn (growth rs) (Ici 0) := by
  induction rs using List.reverseRecOn with
  | nil => exact (hr.1 rfl).elim
  | append_singleton rs b ih =>
    have hb : 0 < b := hr.2 b (by simp)
    by_cases hrs : rs = []
    · subst rs
      simp only [List.nil_append] at *
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [(one_clock b t).1, (one_clock b t).2]
        exact ⟨Real.exp_pos _, hb⟩
      · intro t ht u hu htu
        rw [(one_clock b t).2, (one_clock b u).2]
    · have hr0 : Positive rs := ⟨hrs, fun a ha => hr.2 a (List.mem_append_left _ ha)⟩
      obtain ⟨hp, ha⟩ := ih hr0
      have he := extension_growth rs hb hp ha
      refine ⟨?_, he.2.1.antitoneOn⟩
      intro t ht
      exact ⟨mean_positive _ hr.2 t ht, (hp t ht).2.trans (he.1 t ht)⟩

private theorem window_strictAnti (rs : List ℝ) (hp : ∀ t ∈ Ici (0:ℝ), 0 < mean rs t)
    (ha : StrictAntiOn (growth rs) (Ici 0)) {h : ℝ} (hh : 0 < h) :
    StrictAntiOn (window rs h) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact ((smooth rs).continuous.comp (continuous_id.add continuous_const)).continuousOn.div
      (smooth rs).continuous.continuousOn (fun t ht => (hp t ht).ne')
  · intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hth : 0 ≤ t+h := by linarith
    have hnum := ((smooth rs (t+h)).hasDerivAt).comp t ((hasDerivAt_id t).add_const h)
    have hd := hnum.div ((smooth rs t).hasDerivAt) (hp t ht0).ne'
    change HasDerivAt (window rs h) _ t at hd
    rw [hd.deriv]
    have hg := ha ht0 hth (lt_add_of_pos_right t hh)
    change deriv (mean rs) (t+h) / mean rs (t+h) < deriv (mean rs) t / mean rs t at hg
    have hcross := (div_lt_div_iff₀ (hp (t+h) hth) (hp t ht0)).mp hg
    apply div_neg_of_neg_of_pos
    · simp only [one_mul, mul_one, Function.comp_def, id_eq]
      nlinarith
    · exact sq_pos_of_pos (hp t ht0)

theorem decline (rs : List ℝ) (hr : Positive rs) (hsize : 2 ≤ rs.length) :
    StrictAntiOn (growth rs) (Ici 0) ∧ ∀ h : ℝ, 0 < h → StrictAntiOn (window rs h) (Ici 0) := by
  have hanti : StrictAntiOn (growth rs) (Ici 0) := by
    induction rs using List.reverseRecOn with
    | nil => simp at hsize
    | append_singleton rs b ih =>
      have hrs : rs ≠ [] := by intro h; subst rs; simp at hsize
      have hr0 : Positive rs := ⟨hrs, fun a ha => hr.2 a (List.mem_append_left _ ha)⟩
      obtain ⟨hp, ha⟩ := hierarchy_properties rs hr0
      exact (extension_growth rs (hr.2 b (by simp)) hp ha).2.1
  refine ⟨hanti, fun h hh => window_strictAnti rs (fun t ht =>
    (hierarchy_properties rs hr).1 t ht |>.1) hanti hh⟩

theorem reinforce (rs : List ℝ) (hr : Positive rs) {b : ℝ} (hb : 0 < b)
    (t h : ℝ) (ht : 0 ≤ t) (hh : 0 < h) :
    growth rs t < growth (rs++[b]) t ∧ window rs h t < window (rs++[b]) h t := by
  obtain ⟨hp, ha⟩ := hierarchy_properties rs hr
  have he := extension_growth rs hb hp ha
  exact ⟨he.1 t ht, he.2.2 h t hh ht⟩

private theorem highest_bounds (rs : List ℝ) {z : ℝ} (hz : highest rs < z) :
    0 < z ∧ ∀ b ∈ rs, b < z := by
  induction rs with
  | nil => exact ⟨hz, by simp⟩
  | cons b rs ih =>
    change max b (highest rs) < z at hz
    obtain ⟨hb, hrest⟩ := max_lt_iff.mp hz
    obtain ⟨hz0, hmem⟩ := ih hrest
    exact ⟨hz0, fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ hb) (hmem a)⟩

private theorem mean_upper (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b) {z : ℝ}
    (hz : 0 < z) (hbound : ∀ b ∈ rs, b < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, mean rs t ≤ C * Real.exp (z*t) := by
  induction rs using List.reverseRecOn with
  | nil =>
    refine ⟨1, by norm_num, ?_⟩
    intro t ht
    simp only [mean, List.foldl_nil, one_mul]
    exact Real.one_le_exp (mul_nonneg hz.le ht)
  | append_singleton rs b ih =>
    have hb : 0 < b := hrs b (by simp)
    have hbz : b < z := hbound b (by simp)
    obtain ⟨C, hC, hCf⟩ := ih
      (fun a ha => hrs a (List.mem_append_left _ ha))
      (fun a ha => hbound a (List.mem_append_left _ ha))
    refine ⟨C*(1+b/(z-b)), by positivity, ?_⟩
    intro t ht
    have hk : Continuous (fun u : ℝ => Real.exp (-b*u)*mean rs u) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (smooth rs).continuous
    have hg : Continuous (fun u : ℝ => C*Real.exp ((z-b)*u)) := by fun_prop
    have hI : (∫ u in (0:ℝ)..t, Real.exp (-b*u)*mean rs u) ≤ C/(z-b)*Real.exp ((z-b)*t) := by
      have hi := intervalIntegral.integral_mono_on (μ := volume) ht (hk.intervalIntegrable 0 t) (hg.intervalIntegrable 0 t)
        (fun u hu => (mul_le_mul_of_nonneg_left (hCf u hu.1) (Real.exp_pos _).le).trans_eq (by
          rw [mul_left_comm, ← Real.exp_add]
          congr 1
          ring))
      have he := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp) (a := (0:ℝ)) (b := t) (z-b)
      simp only [mul_zero] at he
      have hexp : (∫ u in (0:ℝ)..(z-b)*t, Real.exp u) = Real.exp ((z-b)*t)-1 := by
        convert integral_exp (a := (0:ℝ)) (b := (z-b)*t) using 1 <;> simp
      have heval := he.trans hexp
      have hiE : (∫ u in (0:ℝ)..t, Real.exp ((z-b)*u)) = (Real.exp ((z-b)*t)-1)/(z-b) :=
        (eq_div_iff (sub_ne_zero.mpr (Ne.symm hbz.ne))).mpr (by linarith [heval])
      rw [intervalIntegral.integral_const_mul, hiE] at hi
      calc
        _ ≤ C*((Real.exp ((z-b)*t)-1)/(z-b)) := hi
        _ ≤ C*(Real.exp ((z-b)*t)/(z-b)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith) (by linarith)) hC.le
        _ = _ := by ring
    rw [mean_snoc]
    change mean rs t + b*Real.exp (b*t)*(∫ u in (0:ℝ)..t, Real.exp (-b*u)*mean rs u) ≤ _
    calc
      _ ≤ C*Real.exp (z*t) + b*Real.exp (b*t)*(C/(z-b)*Real.exp ((z-b)*t)) :=
        add_le_add (hCf t ht) (mul_le_mul_of_nonneg_left hI (mul_pos hb (Real.exp_pos _)).le)
      _ = _ := by
        have he : Real.exp (b*t)*Real.exp ((z-b)*t) = Real.exp (z*t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        linear_combination b*C/(z-b)*he

private theorem highest_lt_of_bounds (rs : List ℝ) {z : ℝ} (hz : 0 < z)
    (hbound : ∀ b ∈ rs, b < z) : highest rs < z := by
  induction rs with
  | nil => exact hz
  | cons b rs ih =>
    exact max_lt (hbound b (by simp)) (ih fun a ha => hbound a (by simp [ha]))

private theorem weighted_decay (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b) {z : ℝ}
    (hz : highest rs < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-z*t)*mean rs t) (Ioi 0) ∧
      Tendsto (fun t : ℝ => Real.exp (-z*t)*mean rs t) atTop (𝓝 0) := by
  let a := (highest rs+z)/2
  have hza : a < z := by dsimp [a]; linarith
  have hLa : highest rs < a := by dsimp [a]; linarith
  obtain ⟨ha0, ha⟩ := highest_bounds rs hLa
  obtain ⟨C, hC, hCf⟩ := mean_upper rs hrs ha0 ha
  have hpoint (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.exp (-z*t)*mean rs t ∧
      Real.exp (-z*t)*mean rs t ≤ C*Real.exp ((a-z)*t) := by
    refine ⟨mul_nonneg (Real.exp_pos _).le (mean_positive rs hrs t ht).le, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hCf t ht) (Real.exp_pos _).le).trans_eq (by
      rw [mul_left_comm, ← Real.exp_add]
      congr 1
      ring)
  have hcont : Continuous (fun t : ℝ => Real.exp (-z*t)*mean rs t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (smooth rs).continuous
  refine ⟨?_, ?_⟩
  · apply ((integrableOn_exp_mul_Ioi (a := a-z) (by linarith) 0).const_mul C).mono'
      hcont.aestronglyMeasurable.restrict
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all volume fun t ht => by simpa [Real.norm_eq_abs, abs_of_nonneg (mean_positive rs hrs t ht.le).le] using (hpoint t ht.le).2
  · apply squeeze_zero' (eventually_atTop.2 ⟨0, fun t ht => (hpoint t ht).1⟩)
      (eventually_atTop.2 ⟨0, fun t ht => (hpoint t ht).2⟩)
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (show a-z < 0 by linarith)).mpr tendsto_id)).const_mul C

private theorem weighted_derivative_integrable (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b) {z : ℝ}
    (hz : highest rs < z) : IntegrableOn (fun t : ℝ => Real.exp (-z*t)*deriv (mean rs) t) (Ioi 0) := by
  induction rs using List.reverseRecOn with
  | nil => simp [mean]
  | append_singleton rs b ih =>
    have hz0 := (highest_bounds (rs++[b]) hz).1
    have hbound := (highest_bounds (rs++[b]) hz).2
    have hr0 : ∀ a ∈ rs, 0 < a := fun a ha => hrs a (List.mem_append_left _ ha)
    have hzold : highest rs < z := highest_lt_of_bounds rs hz0 fun a ha => hbound a (List.mem_append_left _ ha)
    have hi := (ih hr0 hzold).add ((weighted_decay (rs++[b]) hrs hz).1.const_mul b)
    convert hi using 1
    funext t
    rw [drift]
    simp only [Pi.add_apply]
    ring

private theorem laplace_derivative (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b) {z : ℝ}
    (hz : highest rs < z) :
    (∫ t in Ioi (0:ℝ), Real.exp (-z*t)*deriv (mean rs) t) = z*laplace (mean rs) z-1 := by
  have hm := (weighted_decay rs hrs hz).1
  have hd := weighted_derivative_integrable rs hrs hz
  have hprim (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-z*u)*mean rs u)
      (Real.exp (-z*t)*deriv (mean rs) t-z*(Real.exp (-z*t)*mean rs t)) t := by
    convert (((hasDerivAt_id t).const_mul (-z)).exp).mul ((smooth rs t).hasDerivAt) using 1 <;>
      (try funext u) <;> dsimp <;> ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hprim t)
    (hd.sub (hm.const_mul z)) (weighted_decay rs hrs hz).2
  rw [integral_sub hd (hm.const_mul z), integral_const_mul] at hFTC
  simp only [mul_zero, Real.exp_zero, initial, mul_one, zero_sub] at hFTC
  rw [laplace, integral_Ici_eq_integral_Ioi]
  linarith


private theorem denominator_pos (rs : List ℝ) {z : ℝ} (hbound : ∀ b ∈ rs, b < z) :
    0 < denominator rs z := by
  induction rs with
  | nil => norm_num [denominator]
  | cons b rs ih =>
    change 0 < (z-b)*denominator rs z
    exact mul_pos (sub_pos.mpr (hbound b (by simp))) (ih fun a ha => hbound a (by simp [ha]))

theorem transform (rs : List ℝ) (hrs : Positive rs) {z : ℝ} (hz : highest rs < z) :
    laplace (mean rs) z = z^(rs.length-1)/denominator rs z := by
  induction rs using List.reverseRecOn with
  | nil => exact (hrs.1 rfl).elim
  | append_singleton rs b ih =>
    have hbound := (highest_bounds (rs++[b]) hz).2
    have hbz : b < z := hbound b (by simp)
    have hbzne : z-b ≠ 0 := (sub_pos.mpr hbz).ne'
    by_cases hrnil : rs = []
    · subst rs
      simp only [List.nil_append] at *
      have hm : mean [b] = fun t => Real.exp (b*t) := funext fun t => (one_clock b t).1
      rw [laplace, hm, integral_Ici_eq_integral_Ioi]
      have he : (fun t : ℝ => Real.exp (-z*t)*Real.exp (b*t)) = fun t => Real.exp ((b-z)*t) := by
        funext t
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, integral_exp_mul_Ioi (a := b-z) (by linarith) 0]
      simp only [mul_zero, Real.exp_zero, denominator, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.length_singleton, Nat.sub_self, pow_zero]
      field_simp [sub_ne_zero.mpr hbz.ne, hbzne]
      <;> ring
    · have hr0 : ∀ a ∈ rs, 0 < a := fun a ha => hrs.2 a (List.mem_append_left _ ha)
      have hbo : ∀ a ∈ rs, a < z := fun a ha => hbound a (List.mem_append_left _ ha)
      have hzold := highest_lt_of_bounds rs (highest_bounds (rs++[b]) hz).1 hbo
      have hi := ih ⟨hrnil, hr0⟩ hzold
      have hfd := weighted_derivative_integrable rs hr0 hzold
      have hym := (weighted_decay (rs++[b]) hrs.2 hz).1
      have hdrift : (∫ t in Ioi (0:ℝ), Real.exp (-z*t)*deriv (mean (rs++[b])) t) =
          (∫ t in Ioi (0:ℝ), Real.exp (-z*t)*deriv (mean rs) t) + b*laplace (mean (rs++[b])) z := by
        rw [laplace, integral_Ici_eq_integral_Ioi]
        calc
          _ = ∫ t in Ioi (0:ℝ), Real.exp (-z*t)*deriv (mean rs) t +
              b*(Real.exp (-z*t)*mean (rs++[b]) t) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => by dsimp only; rw [drift]; ring
          _ = _ := by rw [integral_add hfd (hym.const_mul b), integral_const_mul]
      rw [laplace_derivative (rs++[b]) hrs.2 hz, laplace_derivative rs hr0 hzold] at hdrift
      have hstep : (z-b)*laplace (mean (rs++[b])) z = z*laplace (mean rs) z := by linarith
      have hden : denominator (rs++[b]) z = denominator rs z*(z-b) := by
        simp [denominator, List.map_append, List.prod_append]
      rw [hden, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      apply (eq_div_iff (mul_ne_zero (denominator_pos rs hbo).ne' hbzne)).mpr
      calc
        _ = z*(laplace (mean rs) z*denominator rs z) := by
          linear_combination denominator rs z*hstep
        _ = z*z^(rs.length-1) := by rw [(eq_div_iff (denominator_pos rs hbo).ne').mp hi]
        _ = z^rs.length := by
          have hl : rs.length-1+1 = rs.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hrnil)
          rw [← pow_succ', hl]

private theorem pairsum_snoc (rs : List ℝ) (b : ℝ) :
    pairsum (rs++[b]) = pairsum rs + b * rs.sum := by
  induction rs with
  | nil => simp [pairsum]
  | cons a rs ih => simp [pairsum, List.sum_append, ih]; ring

private theorem founder_deriv (rs : List ℝ) : deriv (mean rs) 0 = rs.sum := by
  induction rs using List.reverseRecOn with
  | nil => simp [mean]
  | append_singleton rs b ih => simp [drift, initial, ih]

private theorem founder_second_deriv (rs : List ℝ) :
    deriv (deriv (mean rs)) 0 = rs.sum^2 - pairsum rs := by
  induction rs using List.reverseRecOn with
  | nil => simp [mean, pairsum]
  | append_singleton rs b ih =>
    have hc := smooth_order rs 2
    change ContDiff ℝ (1+1 : ℕ∞ω) (mean rs) at hc
    have hf : Differentiable ℝ (deriv (mean rs)) :=
      (hc.deriv').differentiable (by norm_num)
    have hfun : deriv (mean (rs++[b])) = fun t => deriv (mean rs) t + b * mean (rs++[b]) t :=
      funext (drift rs b)
    have hd := (hf 0).hasDerivAt.add (((smooth (rs++[b])) 0).hasDerivAt.const_mul b)
    change HasDerivAt (fun t => deriv (mean rs) t + b * mean (rs++[b]) t) _ 0 at hd
    rw [hfun, hd.deriv]
    rw [ih, founder_deriv, pairsum_snoc]
    simp only [List.sum_append, List.sum_singleton]
    ring

theorem founder_rates (rs : List ℝ) (hr : Positive rs) :
    growth rs 0 = rs.sum ∧ deriv (growth rs) 0 = -pairsum rs := by
  refine ⟨by simp [growth, initial, founder_deriv], ?_⟩
  have hc := smooth_order rs 2
  change ContDiff ℝ (1+1 : ℕ∞ω) (mean rs) at hc
  have hf : Differentiable ℝ (deriv (mean rs)) :=
    (hc.deriv').differentiable (by norm_num)
  have hd := (hf 0).hasDerivAt.div ((smooth rs) 0).hasDerivAt (by simp [initial])
  change HasDerivAt (growth rs) _ 0 at hd
  rw [hd.deriv, founder_second_deriv, founder_deriv, initial]
  ring

private theorem homogeneous_zero (rs : List ℝ) : homogeneous rs 0 = 1 := by
  induction rs with
  | nil => simp [homogeneous]
  | cons b rs ih => simp [homogeneous, ih]

private theorem homogeneous_cons_succ (rs : List ℝ) (b : ℝ) (n : ℕ) :
    homogeneous (b::rs) (n+1) = homogeneous rs (n+1) + b * homogeneous (b::rs) n := by
  rw [homogeneous, Finset.sum_range_succ']
  simp only [pow_zero, Nat.add_zero, Nat.sub_zero, one_mul]
  rw [homogeneous, Finset.mul_sum]
  conv_lhs => rw [add_comm]
  apply congrArg (homogeneous rs (n+1) + ·)
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n+1-(j+1) = n-j by omega, pow_succ]
  ring

private theorem homogeneous_snoc_succ (rs : List ℝ) (b : ℝ) (n : ℕ) :
    homogeneous (rs++[b]) (n+1) = homogeneous rs (n+1) + b * homogeneous (rs++[b]) n := by
  induction n generalizing rs with
  | zero =>
    induction rs with
    | nil => exact homogeneous_cons_succ [] b 0
    | cons a rs ih =>
      simp only [List.cons_append, homogeneous_cons_succ, homogeneous_zero] at ih ⊢
      linarith
  | succ n ihn =>
    induction rs with
    | nil => exact homogeneous_cons_succ [] b (n+1)
    | cons a rs ih =>
      calc
        homogeneous ((a::rs)++[b]) (n+1+1) =
            homogeneous (rs++[b]) (n+1+1) + a * homogeneous ((a::rs)++[b]) (n+1) :=
          homogeneous_cons_succ (rs++[b]) a (n+1)
        _ = (homogeneous rs (n+1+1) + b * homogeneous (rs++[b]) (n+1)) +
            a * (homogeneous (a::rs) (n+1) + b * homogeneous ((a::rs)++[b]) n) := by
          rw [ih, ihn (a::rs)]
        _ = homogeneous (a::rs) (n+1+1) + b * homogeneous ((a::rs)++[b]) (n+1) := by
          rw [homogeneous_cons_succ rs a (n+1)]
          rw [show homogeneous ((a::rs)++[b]) (n+1) =
            homogeneous (rs++[b]) (n+1) + a * homogeneous ((a::rs)++[b]) n from
              homogeneous_cons_succ (rs++[b]) a n]
          ring

theorem derivative_coefficients (rs : List ℝ) (n : ℕ) :
    iteratedDeriv n (mean rs) 0 = homogeneous rs n := by
  induction n generalizing rs with
  | zero => simp [iteratedDeriv_zero, initial, homogeneous_zero]
  | succ n ihn =>
    induction rs using List.reverseRecOn with
    | nil => simp [mean, iteratedDeriv_const, homogeneous]
    | append_singleton rs b ih =>
      have hfun : deriv (mean (rs++[b])) = fun t => deriv (mean rs) t + b * mean (rs++[b]) t :=
        funext (drift rs b)
      have hc := smooth_order rs (n+1)
      rw [Nat.cast_add, Nat.cast_one] at hc
      have hd := hc.deriv'
      rw [iteratedDeriv_succ', hfun,
        iteratedDeriv_fun_add hd.contDiffAt (contDiff_const.mul (smooth_order _ n)).contDiffAt,
        iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', ih, ihn,
        homogeneous_snoc_succ]

private def coefficientSeries (rs : List ℝ) : PowerSeries ℝ := PowerSeries.mk (homogeneous rs)
private def reciprocalPolynomial (rs : List ℝ) : Polynomial ℝ :=
  (rs.map fun b => 1-Polynomial.C b*Polynomial.X).prod

private theorem coefficientSeries_step (rs : List ℝ) (b : ℝ) :
    (1-PowerSeries.C b*PowerSeries.X) * coefficientSeries (b::rs) = coefficientSeries rs := by
  ext n
  cases n with
  | zero => simp [coefficientSeries, homogeneous_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [sub_mul, one_mul, mul_assoc]
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coefficientSeries, PowerSeries.coeff_mk]
    rw [homogeneous_cons_succ]
    ring

private theorem reciprocal_times_series (rs : List ℝ) :
    (reciprocalPolynomial rs : PowerSeries ℝ) * coefficientSeries rs = 1 := by
  induction rs with
  | nil =>
    ext n
    simp [reciprocalPolynomial, coefficientSeries, homogeneous, PowerSeries.coeff_one]
  | cons b rs ih =>
    have hp : (reciprocalPolynomial (b::rs) : PowerSeries ℝ) =
        (1-PowerSeries.C b*PowerSeries.X)*(reciprocalPolynomial rs : PowerSeries ℝ) := by
      simp [reciprocalPolynomial]
    rw [hp, mul_assoc, mul_comm (reciprocalPolynomial rs : PowerSeries ℝ),
      ← mul_assoc, coefficientSeries_step, mul_comm, ih]

private theorem reciprocal_eq_inverse (rs : List ℝ) :
    (reciprocalPolynomial rs : PowerSeries ℝ) = PowerSeries.invOfUnit (coefficientSeries rs) 1 := by
  have hI := PowerSeries.mul_invOfUnit (coefficientSeries rs) 1 (by simp [coefficientSeries, homogeneous_zero])
  calc
    (reciprocalPolynomial rs : PowerSeries ℝ) = (reciprocalPolynomial rs : PowerSeries ℝ) *
      (coefficientSeries rs * PowerSeries.invOfUnit (coefficientSeries rs) 1) := by rw [hI, mul_one]
    _ = _ := by rw [← mul_assoc, reciprocal_times_series, one_mul]

private theorem inverse_prefix (φ ψ : PowerSeries ℝ) (n : ℕ)
    (he : ∀ j ≤ n, PowerSeries.coeff j φ = PowerSeries.coeff j ψ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit φ 1) = PowerSeries.coeff n (PowerSeries.invOfUnit ψ 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit]
    split_ifs with hn
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs with hxn
      · rw [he x.1 (by have := Finset.mem_antidiagonal.mp hx; omega),
          ih x.2 hxn (fun j hj => he j (by omega))]
      · rfl

private theorem reciprocal_degree (rs : List ℝ) : (reciprocalPolynomial rs).natDegree ≤ rs.length := by
  induction rs with
  | nil => simp [reciprocalPolynomial]
  | cons b rs ih =>
    have hp : (1-Polynomial.C b*Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
    simp only [reciprocalPolynomial, List.map_cons, List.prod_cons, List.length_cons] at *
    exact Polynomial.natDegree_mul_le.trans (by omega)

private theorem reciprocal_perm {rs qs : List ℝ} (hp : rs.Perm qs) :
    reciprocalPolynomial rs = reciprocalPolynomial qs := by
  exact (hp.map (fun b => 1-Polynomial.C b*Polynomial.X)).prod_eq

private theorem reciprocal_eval_zero (rs : List ℝ) {a : ℝ} (ha : a ≠ 0) :
    (reciprocalPolynomial rs).eval a⁻¹ = 0 ↔ a ∈ rs := by
  induction rs with
  | nil => simp [reciprocalPolynomial]
  | cons b rs ih =>
    have hz : (1-b*a⁻¹ = 0) ↔ a=b := by
      constructor
      · intro h
        field_simp [ha] at h
        linarith
      · rintro rfl
        simp [ha]
    simpa only [reciprocalPolynomial, List.map_cons, List.prod_cons,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_eq_zero, hz, List.mem_cons] using or_congr Iff.rfl ih

private theorem reciprocal_injective {rs qs : List ℝ}
    (hr : ∀ a ∈ rs, a ≠ 0) (hq : ∀ a ∈ qs, a ≠ 0)
    (he : reciprocalPolynomial rs = reciprocalPolynomial qs) : rs.Perm qs := by
  classical
  induction rs generalizing qs with
  | nil =>
    cases qs with
    | nil => exact List.Perm.refl _
    | cons b qs =>
      have hb : b ≠ 0 := hq b (by simp)
      have hz := (reciprocal_eval_zero (b::qs) hb).mpr (by simp)
      rw [← he] at hz
      simpa [reciprocalPolynomial] using hz
  | cons a rs ih =>
    have ha : a ≠ 0 := hr a (by simp)
    have hamem : a ∈ qs := (reciprocal_eval_zero qs ha).mp (by
      rw [← he]
      exact (reciprocal_eval_zero (a::rs) ha).mpr (by simp))
    have hperm := List.perm_cons_erase hamem
    rw [reciprocal_perm hperm] at he
    have hfac : (1-Polynomial.C a*Polynomial.X : Polynomial ℝ) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : Polynomial ℝ => p.coeff 0) hz
      simpa using hh
    have htail : reciprocalPolynomial rs = reciprocalPolynomial (qs.erase a) := by
      apply mul_left_cancel₀ hfac
      simpa only [reciprocalPolynomial, List.map_cons, List.prod_cons] using he
    have hi := ih (fun b hb => hr b (List.mem_cons_of_mem a hb))
      (fun b hb => hq b (List.mem_of_mem_erase hb)) htail
    exact (List.Perm.cons a hi).trans hperm.symm

theorem finite_identification {R : ℕ} {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs)
    (hs : rs.length ≤ R) (ht : qs.length ≤ R)
    (he : ∀ k ≤ R, iteratedDeriv k (mean rs) 0 = iteratedDeriv k (mean qs) 0) : rs.Perm qs := by
  have hcoeff : ∀ j ≤ R, PowerSeries.coeff j (coefficientSeries rs) =
      PowerSeries.coeff j (coefficientSeries qs) := by
    intro j hj
    simpa only [coefficientSeries, PowerSeries.coeff_mk, ← derivative_coefficients] using he j hj
  have hpoly : reciprocalPolynomial rs = reciprocalPolynomial qs := by
    apply Polynomial.ext
    intro j
    by_cases hj : j ≤ R
    · have hi := inverse_prefix (coefficientSeries rs) (coefficientSeries qs) j
        (fun k hk => hcoeff k (hk.trans hj))
      rw [← reciprocal_eq_inverse, ← reciprocal_eq_inverse] at hi
      simpa only [Polynomial.coeff_coe] using hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reciprocal_degree rs) (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reciprocal_degree qs) (by omega))]
  exact reciprocal_injective (fun a ha => (hr.2 a ha).ne') (fun a ha => (hq.2 a ha).ne') hpoly

/-- Proof route: use the manuscript's finite coefficient identification argument for the complete curve as well, with unique derivatives on the nonnegative half-line. No general Laplace uniqueness is assumed. -/
theorem rate_identifiability {rs qs : List ℝ} (hr : Positive rs) (hq : Positive qs) :
    (∀ t ∈ Ici (0:ℝ), mean rs t = mean qs t) ↔ rs.Perm qs := by
  constructor
  · intro he
    apply finite_identification (R := max rs.length qs.length) hr hq (le_max_left _ _) (le_max_right _ _)
    intro k hk
    have hi := iteratedDerivWithin_congr (n := k) he (show (0:ℝ) ∈ Ici 0 by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (smooth_order rs k).contDiffAt (by simp),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (smooth_order qs k).contDiffAt (by simp)] at hi
    exact hi
  · exact perm_mean hr hq

theorem labelled_rate (rs : List ℝ) (b : ℝ) :
    deriv (mean (rs++[b])) 0 - deriv (mean rs) 0 = b := by rw [drift, initial]; ring

private theorem mean_extension_ge (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b)
    {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) : mean rs t ≤ mean (rs++[b]) t := by
  rw [mean_snoc]
  apply le_add_of_nonneg_right
  apply mul_nonneg (mul_pos hb (Real.exp_pos _)).le
  exact intervalIntegral.integral_nonneg ht fun u hu =>
    mul_nonneg (Real.exp_pos _).le (mean_positive rs hrs u hu.1).le

private theorem iterated_drift (rs : List ℝ) (b t : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (mean (rs++[b])) t =
      iteratedDeriv (n+1) (mean rs) t+b*iteratedDeriv n (mean (rs++[b])) t := by
  have hfun : deriv (mean (rs++[b])) = fun t => deriv (mean rs) t+b*mean (rs++[b]) t :=
    funext (drift rs b)
  have hc := smooth_order rs (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hc
  rw [iteratedDeriv_succ', hfun,
    iteratedDeriv_fun_add hc.deriv'.contDiffAt (contDiff_const.mul (smooth_order _ n)).contDiffAt,
    iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']

private theorem derivative_bounds (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ iteratedDeriv n (mean rs) t ∧ iteratedDeriv n (mean rs) t ≤ rs.sum^n*mean rs t := by
  induction n generalizing rs with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, one_mul] using
      And.intro (mean_positive rs hrs t ht).le (le_refl (mean rs t))
  | succ n ihn =>
    induction rs using List.reverseRecOn with
    | nil => simp [mean, iteratedDeriv_const]
    | append_singleton rs b ih =>
      have hb : 0 < b := hrs b (by simp)
      have hr0 : ∀ a ∈ rs, 0 < a := fun a ha => hrs a (List.mem_append_left _ ha)
      have hS : 0 ≤ rs.sum := List.sum_nonneg fun a ha => (hr0 a ha).le
      obtain ⟨hp0, hp1⟩ := ih hr0
      obtain ⟨hq0, hq1⟩ := ihn (rs++[b]) hrs
      simp only [List.sum_append, List.sum_singleton] at hq1 ⊢
      rw [iterated_drift]
      refine ⟨add_nonneg hp0 (mul_nonneg hb.le hq0), ?_⟩
      have hmean := mean_extension_ge rs hr0 hb ht
      have hp2 : rs.sum^(n+1) ≤ rs.sum*(rs.sum+b)^n := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS (by linarith) n) hS
      calc
        _ ≤ rs.sum^(n+1)*mean rs t + b*((rs.sum+b)^n*mean (rs++[b]) t) :=
          add_le_add hp1 (mul_le_mul_of_nonneg_left hq1 hb.le)
        _ ≤ rs.sum^(n+1)*mean (rs++[b]) t + b*((rs.sum+b)^n*mean (rs++[b]) t) :=
          add_le_add (mul_le_mul_of_nonneg_left hmean (pow_nonneg hS _)) le_rfl
        _ ≤ (rs.sum*(rs.sum+b)^n)*mean (rs++[b]) t+b*((rs.sum+b)^n*mean (rs++[b]) t) :=
          add_le_add (mul_le_mul_of_nonneg_right hp2 (mean_positive _ hrs t ht).le) le_rfl
        _ = _ := by rw [pow_succ']; ring

private theorem mean_monotone (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b) :
    MonotoneOn (mean rs) (Ici (0:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (smooth rs).continuous.continuousOn
    (fun t ht => (smooth rs t).differentiableWithinAt)
  intro t ht
  simpa only [iteratedDeriv_one] using (derivative_bounds rs hrs 1 t (interior_subset ht)).1

private theorem approx_zero (rs : List ℝ) (K : ℕ) : approx rs 0 K = 1 := by
  unfold approx
  rw [Finset.sum_eq_single 0]
  · simp [homogeneous_zero]
  · intro j hj hj0
    simp [zero_pow hj0]
  · simp

private theorem taylor_approx (rs : List ℝ) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    taylorWithinEval (mean rs) K (uIcc (0:ℝ) t) 0 t = approx rs t K := by
  rw [taylor_within_apply, approx]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (ne_of_lt ht))
    (smooth_order rs j).contDiffAt (by simp), derivative_coefficients]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem taylor_remainder_bounds (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b)
    (t : ℝ) (ht : 0 ≤ t) (K : ℕ) :
    0 ≤ mean rs t-approx rs t K ∧ mean rs t-approx rs t K ≤
      mean rs t * ((rs.sum*t)^(K+1)/(Nat.factorial (K+1) : ℝ)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [initial, approx_zero]
  obtain ⟨u, hu, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := mean rs) (n := K)
    (ne_of_lt ht) (smooth_order rs (K+1)).contDiffOn
  rw [taylor_approx rs K ht, sub_zero] at hrem
  rw [uIoo_of_lt ht] at hu
  obtain ⟨hd0, hd1⟩ := derivative_bounds rs hrs (K+1) u hu.1.le
  have hS : 0 ≤ rs.sum := List.sum_nonneg fun a ha => (hrs a ha).le
  have hD : iteratedDeriv (K+1) (mean rs) u ≤ rs.sum^(K+1)*mean rs t :=
    hd1.trans (mul_le_mul_of_nonneg_left (mean_monotone rs hrs hu.1.le ht.le hu.2.le) (pow_nonneg hS _))
  rw [hrem]
  refine ⟨div_nonneg (mul_nonneg hd0 (pow_nonneg ht.le _)) (Nat.cast_nonneg _), ?_⟩
  calc
    _ ≤ (rs.sum^(K+1)*mean rs t)*t^(K+1)/(Nat.factorial (K+1) : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (pow_nonneg ht.le _)) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; ring

private theorem approx_tendsto (rs : List ℝ) (hrs : ∀ b ∈ rs, 0 < b)
    (t : ℝ) (ht : 0 ≤ t) : Tendsto (approx rs t) atTop (𝓝 (mean rs t)) := by
  have hzero : Tendsto (fun K => mean rs t-approx rs t K) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun K => (taylor_remainder_bounds rs hrs t ht K).1)
      (Filter.Eventually.of_forall fun K => (taylor_remainder_bounds rs hrs t ht K).2)
    simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop (rs.sum*t)).comp
      (tendsto_add_atTop_nat 1)).const_mul (mean rs t)
  have hh := hzero.const_sub (mean rs t)
  simpa using hh

private theorem exponential_term_bound (x : ℝ) (hx : 0 ≤ x) (K i : ℕ) :
    x^(K+1+i)/(Nat.factorial (K+1+i) : ℝ) ≤
      (x^(K+1)/(Nat.factorial (K+1) : ℝ))*(x/(K+2 : ℕ))^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hratio : x/(K+1+i+1 : ℕ) ≤ x/(K+2 : ℕ) :=
      div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast (show K+2 ≤ K+1+i+1 by omega))
    have hstep : x^(K+1+(i+1))/(Nat.factorial (K+1+(i+1)) : ℝ) =
        (x^(K+1+i)/(Nat.factorial (K+1+i) : ℝ))*(x/(K+1+i+1 : ℕ)) := by
      rw [show K+1+(i+1) = (K+1+i)+1 by omega, pow_succ, Nat.factorial_succ]
      push_cast
      field_simp
    rw [hstep, pow_succ]
    exact (mul_le_mul ih hratio (div_nonneg hx (Nat.cast_nonneg _))
      (mul_nonneg (div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)) (pow_nonneg (by positivity) _))).trans_eq (by ring)

/-- Proof-route replacement: all-order drift bounds and Taylor's Lagrange remainder establish convergence directly, followed by the original geometric tail bound. The prior manuscript justified the expansion through an exponential-polynomial representation. -/
theorem certified_error (rs : List ℝ) (hr : Positive rs) (t : ℝ) (ht : 0 ≤ t)
    (K : ℕ) (hk : rs.sum*t < (K+2:ℕ)) :
    0 ≤ mean rs t - approx rs t K ∧ mean rs t - approx rs t K ≤ errorBound rs t K := by
  let x := rs.sum*t
  let r := x/(K+2 : ℕ)
  let E := x^(K+1)/(Nat.factorial (K+1) : ℝ)
  have hS : 0 ≤ rs.sum := List.sum_nonneg fun a ha => (hr.2 a ha).le
  have hx : 0 ≤ x := mul_nonneg hS ht
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity : (0:ℝ) < (K+2 : ℕ))).mpr hk
  have hcoeff (j : ℕ) : homogeneous rs j ≤ rs.sum^j := by
    have h := (derivative_bounds rs hr.2 j 0 (by norm_num)).2
    simpa only [initial, mul_one, derivative_coefficients] using h
  have hterm (i : ℕ) : homogeneous rs (K+1+i)*t^(K+1+i)/(Nat.factorial (K+1+i) : ℝ) ≤ E*r^i := by
    calc
      _ ≤ rs.sum^(K+1+i)*t^(K+1+i)/(Nat.factorial (K+1+i) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoeff _) (pow_nonneg ht _)) (Nat.cast_nonneg _)
      _ = x^(K+1+i)/(Nat.factorial (K+1+i) : ℝ) := by rw [mul_pow]
      _ ≤ E*r^i := exponential_term_bound x hx K i
  have hfinite (N : ℕ) : approx rs t (K+1+N) ≤ approx rs t K+E*∑ i ∈ Finset.range (N+1), r^i := by
    unfold approx
    rw [show K+1+N+1 = (K+1)+(N+1) by omega, Finset.sum_range_add, Finset.mul_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i hi => hterm i)
  have hA : Tendsto (fun N => approx rs t (K+1+N)) atTop (𝓝 (mean rs t)) := by
    simpa only [Function.comp_def, Nat.add_comm] using (approx_tendsto rs hr.2 t ht).comp (tendsto_add_atTop_nat (K+1))
  have hG := ((hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun N => approx rs t K+E*∑ i ∈ Finset.range (N+1), r^i) atTop
      (𝓝 (approx rs t K+E*(1-r)⁻¹)) := tendsto_const_nhds.add (hG.const_mul E)
  have hu := le_of_tendsto_of_tendsto hA hR (Filter.Eventually.of_forall hfinite)
  refine ⟨(taylor_remainder_bounds rs hr.2 t ht K).1, ?_⟩
  change mean rs t-approx rs t K ≤ E/(1-r)
  simpa only [div_eq_mul_inv] using (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hu))

private theorem quotient_eventually_lower (F G F' G' : ℝ → ℝ) (A B : ℝ)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hG : ∀ t, HasDerivAt G (G' t) t)
    (hGtop : Tendsto G atTop atTop) (hGp : ∀ᶠ t in atTop, 0 < G' t)
    (hratio : Tendsto (fun t => F' t/G' t) atTop (𝓝 A)) (hBA : B < A) :
    ∀ᶠ t in atTop, B < F t/G t := by
  let D := (B+A)/2
  have hBD : B < D := by dsimp [D]; linarith
  have hDA : D < A := by dsimp [D]; linarith
  have htail := hGp.and (hratio.eventually (Ioi_mem_nhds hDA))
  obtain ⟨T,hT⟩ := eventually_atTop.mp htail
  let H := fun t => F t-D*G t
  have hHD (t : ℝ) : HasDerivAt H (F' t-D*G' t) t := by
    convert (hF t).sub ((hG t).const_mul D) using 1
  have hm : MonotoneOn H (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t _ => (hHD t).continuousAt.continuousWithinAt)
      (fun t _ => (hHD t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hHD t).deriv]
    have he := hT t (interior_subset ht)
    have hh := (lt_div_iff₀ he.1).mp he.2
    linarith
  have hlim : Tendsto (fun t => D+(F T-D*G T)/G t) atTop (𝓝 D) := by
    have hh := (tendsto_inv_atTop_zero.comp hGtop).const_mul (F T-D*G T)
    simpa only [mul_zero, add_zero, div_eq_mul_inv, Function.comp_def] using hh.const_add D
  filter_upwards [eventually_ge_atTop T, hGtop.eventually (eventually_gt_atTop 0),
    hlim.eventually (Ioi_mem_nhds hBD)] with t ht hg hlimt
  apply hlimt.trans_le
  apply (le_div_iff₀ hg).mpr
  rw [add_mul, div_mul_cancel₀ _ hg.ne']
  have he := hm (by simp) ht ht
  dsimp [H] at he
  linarith

private theorem quotient_limit (F G F' G' : ℝ → ℝ) (A : ℝ)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hG : ∀ t, HasDerivAt G (G' t) t)
    (hGtop : Tendsto G atTop atTop) (hGp : ∀ᶠ t in atTop, 0 < G' t)
    (hratio : Tendsto (fun t => F' t/G' t) atTop (𝓝 A)) :
    Tendsto (fun t => F t/G t) atTop (𝓝 A) := by
  apply tendsto_order.2
  constructor
  · intro B hBA
    exact quotient_eventually_lower F G F' G' A B hF hG hGtop hGp hratio hBA
  · intro B hAB
    have hnratio : Tendsto (fun t => (-F' t)/G' t) atTop (𝓝 (-A)) := by
      simpa only [neg_div] using hratio.neg
    have hh := quotient_eventually_lower (-F) G (-F') G' (-A) (-B)
      (fun t => (hF t).neg) hG hGtop hGp hnratio (neg_lt_neg hAB)
    filter_upwards [hh] with t ht
    simpa only [Pi.neg_apply, neg_div, neg_lt_neg_iff] using ht

private theorem highest_nonneg (rs : List ℝ) : 0 ≤ highest rs := by
  induction rs with
  | nil => rfl
  | cons b rs ih => exact ih.trans (le_max_right _ _)

private theorem le_highest (rs : List ℝ) {b : ℝ} (hb : b ∈ rs) : b ≤ highest rs := by
  induction rs with
  | nil => simp at hb
  | cons a rs ih =>
    obtain rfl | hb := List.mem_cons.mp hb
    · exact le_max_left _ _
    · exact (ih hb).trans (le_max_right _ _)

private theorem highest_mem (rs : List ℝ) (hpos : 0 < highest rs) : highest rs ∈ rs := by
  induction rs with
  | nil => exact (lt_irrefl _ hpos).elim
  | cons b rs ih =>
    by_cases hb : b ≤ highest rs
    · have he : highest (b::rs) = highest rs := max_eq_right hb
      rw [he] at hpos ⊢
      exact List.mem_cons_of_mem _ (ih hpos)
    · have he : highest (b::rs) = b := max_eq_left (not_le.mp hb).le
      rw [he]
      simp

private theorem highest_pos (rs : List ℝ) (hr : Positive rs) : 0 < highest rs := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil rs hr.1
  exact (hr.2 b hb).trans_le (le_highest rs hb)

private theorem highest_snoc (rs : List ℝ) {b : ℝ} (hb : 0 ≤ b) :
    highest (rs++[b]) = max (highest rs) b := by
  induction rs with
  | nil => simp [highest, max_eq_left hb, max_eq_right hb]
  | cons a rs ih =>
    change max a (highest (rs++[b])) = max (max a (highest rs)) b
    rw [ih, max_assoc]

private theorem highest_perm {rs qs : List ℝ} (hp : rs.Perm qs) : highest rs = highest qs := by
  exact hp.foldr_eq 0

private theorem multiplicity_perm {rs qs : List ℝ} (hp : rs.Perm qs) : multiplicity rs = multiplicity qs := by
  unfold multiplicity
  rw [highest_perm hp]
  exact hp.count_eq _

private theorem lead_perm {rs qs : List ℝ} (hp : rs.Perm qs) : lead rs = lead qs := by
  unfold lead
  rw [highest_perm hp, multiplicity_perm hp, hp.length_eq]
  rw [((hp.filter fun b => b < highest qs).map fun b => highest qs-b).prod_eq]

private theorem lead_pos (rs : List ℝ) (hr : Positive rs) : 0 < lead rs := by
  have hprod : 0 < ((rs.filter fun b => b < highest rs).map fun b => highest rs-b).prod := by
    apply List.prod_pos
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact sub_pos.mpr (of_decide_eq_true (List.mem_filter.mp hb).2)
  unfold lead
  exact div_pos (pow_pos (highest_pos rs hr) _) (mul_pos (by positivity) hprod)

private theorem integral_power_limit (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) (C : ℝ)
    (h : Tendsto (fun t => f t/t^n) atTop (𝓝 C)) :
    Tendsto (fun t => (∫ u in (0:ℝ)..t, f u)/t^(n+1)) atTop (𝓝 (C/(n+1 : ℕ))) := by
  apply quotient_limit (fun t => ∫ u in (0:ℝ)..t, f u) (fun t => t^(n+1)) f
    (fun t => (n+1 : ℕ)*t^n) (C/(n+1 : ℕ))
  · intro t
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  · intro t
    convert (hasDerivAt_id t).pow (n+1) using 1 <;> (try funext u) <;> dsimp <;> norm_num
  · exact tendsto_pow_atTop (by omega)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    positivity
  · convert h.div_const (n+1 : ℕ) using 1
    funext t
    simp only [div_div, mul_comm]

private theorem multiplicity_snoc_max (rs : List ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hmax : highest rs ≤ b) : multiplicity (rs++[b]) = rs.count b+1 := by
  simp only [multiplicity, highest_snoc rs hb, max_eq_right hmax, List.count_append,
    List.count_singleton, beq_self_eq_true, ite_true]

private theorem lead_snoc_max (rs : List ℝ) {b : ℝ} (hb : 0 ≤ b) (hmax : highest rs ≤ b) :
    lead (rs++[b]) = b^rs.length / ((Nat.factorial (rs.count b) : ℝ) *
      ((rs.filter fun a => a < b).map fun a => b-a).prod) := by
  unfold lead
  rw [highest_snoc rs hb, max_eq_right hmax, multiplicity_snoc_max rs hb hmax]
  simp [List.length_append, List.filter_append]

private theorem growth_extension_limit (rs : List ℝ) (hr : Positive rs) (b C A : ℝ) (n : ℕ)
    (hb : 0 < b) (hC : C ≠ 0)
    (hy : Tendsto (fun t => Real.exp (-b*t)*mean (rs++[b]) t/t^n) atTop (𝓝 C))
    (hf : Tendsto (fun t => Real.exp (-b*t)*mean rs t/t^n) atTop (𝓝 0))
    (hg : Tendsto (growth rs) atTop (𝓝 A)) :
    Tendsto (growth (rs++[b])) atTop (𝓝 b) := by
  have hrnew : ∀ a ∈ rs++[b], 0 < a := by
    intro a ha
    obtain ha | ha := List.mem_append.mp ha
    · exact hr.2 a ha
    · have he : a=b := List.mem_singleton.mp ha
      exact he ▸ hb
  have hD : Tendsto (fun t => Real.exp (-b*t)*deriv (mean rs) t/t^n) atTop (𝓝 0) := by
    have hh := hg.mul hf
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [growth]
    field_simp [(mean_positive rs hr.2 t ht.le).ne']
    <;> ring
  have hq := (hD.div hy hC).const_add b
  simp only [zero_div, add_zero] at hq
  apply hq.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [growth, drift]
  simp only [Pi.div_apply]
  field_simp [(mean_positive (rs++[b]) hrnew t ht.le).ne', Real.exp_ne_zero, ht.ne']
  ring

private theorem fast_scaled_limit (rs : List ℝ) (hr : Positive rs) {b : ℝ}
    (hmax : highest rs < b) :
    Tendsto (fun t => Real.exp (-b*t)*mean (rs++[b]) t) atTop (𝓝 (b*laplace (mean rs) b)) := by
  have hf := weighted_decay rs hr.2 hmax
  have hi := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hf.1 tendsto_id
  have hI : Tendsto (fun t => ∫ u in (0:ℝ)..t, Real.exp (-b*u)*mean rs u) atTop
      (𝓝 (laplace (mean rs) b)) := by
    simpa only [laplace, integral_Ici_eq_integral_Ioi, Function.comp_def, id_eq] using hi
  have hh := hf.2.add (hI.const_mul b)
  simp only [zero_add] at hh
  apply hh.congr
  intro t
  rw [mean_snoc]
  unfold extend
  rw [show -b*t = -(b*t) by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

private theorem scaled_power_drop (f : ℝ → ℝ) (b C : ℝ) (k : ℕ) (hk : 0 < k)
    (hf : Tendsto (fun t => Real.exp (-b*t)*f t/t^(k-1)) atTop (𝓝 C)) :
    Tendsto (fun t => Real.exp (-b*t)*f t/t^k) atTop (𝓝 0) := by
  have hh := hf.mul tendsto_inv_atTop_zero
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have he : k-1+1 = k := Nat.sub_add_cancel hk
  rw [← he, pow_succ]
  simp only [Nat.add_sub_cancel]
  field_simp

private theorem repeated_scaled_limit (rs : List ℝ) (hr : Positive rs) (C : ℝ) (k : ℕ) (hk : 0 < k)
    (hf : Tendsto (fun t => Real.exp (-highest rs*t)*mean rs t/t^(k-1)) atTop (𝓝 C)) :
    Tendsto (fun t => Real.exp (-highest rs*t)*mean (rs++[highest rs]) t/t^k) atTop
      (𝓝 (highest rs*C/(k:ℝ))) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-highest rs*t)*mean rs t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (smooth rs).continuous
  have hi := integral_power_limit (fun t => Real.exp (-highest rs*t)*mean rs t) hc (k-1) C hf
  have he : k-1+1 = k := Nat.sub_add_cancel hk
  rw [he] at hi
  have hz := scaled_power_drop (mean rs) (highest rs) C k hk hf
  have hh := hz.add (hi.const_mul (highest rs))
  simp only [zero_add] at hh
  convert hh.congr (fun t => ?_) using 1
  · ring
  rw [mean_snoc]
  unfold extend
  rw [show -highest rs*t = -(highest rs*t) by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

private theorem multiplicity_pos (rs : List ℝ) (hr : Positive rs) : 0 < multiplicity rs := by
  exact List.count_pos_iff.mpr (highest_mem rs (highest_pos rs hr))

private theorem lead_snoc_fast (rs : List ℝ) (hr : Positive rs) {b : ℝ} (hmax : highest rs < b) :
    lead (rs++[b]) = b^rs.length/denominator rs b := by
  have hb : 0 < b := (highest_pos rs hr).trans hmax
  have hn : b ∉ rs := fun h => (not_lt_of_ge (le_highest rs h)) hmax
  have hc : rs.count b = 0 := List.count_eq_zero.mpr hn
  have hf : rs.filter (fun a => a < b) = rs := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true (lt_of_le_of_lt (le_highest rs ha) hmax)
  rw [lead_snoc_max rs hb.le hmax.le, hc, hf]
  simp [denominator]

private theorem lead_snoc_repeat (rs : List ℝ) (hr : Positive rs) :
    lead (rs++[highest rs]) = highest rs/(multiplicity rs : ℝ)*lead rs := by
  have hk := multiplicity_pos rs hr
  have hl := List.length_pos_iff.mpr hr.1
  have he : multiplicity rs-1+1 = multiplicity rs := Nat.sub_add_cancel hk
  have hfact : Nat.factorial (multiplicity rs) = multiplicity rs*Nat.factorial (multiplicity rs-1) := by
    calc
      _ = Nat.factorial (multiplicity rs-1+1) := congrArg Nat.factorial he.symm
      _ = (multiplicity rs-1+1)*Nat.factorial (multiplicity rs-1) := Nat.factorial_succ _
      _ = _ := by rw [he]
  have hpow : (highest rs)^rs.length = highest rs*(highest rs)^(rs.length-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hl]
  rw [lead_snoc_max rs (highest_pos rs hr).le le_rfl]
  change _ = highest rs/(multiplicity rs : ℝ)*lead rs
  rw [show rs.count (highest rs) = multiplicity rs from rfl, hfact, hpow]
  unfold lead
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private def AsymptoticCore (rs : List ℝ) : Prop :=
  Tendsto (fun t => Real.exp (-highest rs*t)*mean rs t/t^(multiplicity rs-1)) atTop (𝓝 (lead rs)) ∧
    Tendsto (growth rs) atTop (𝓝 (highest rs))

private theorem core_perm {rs qs : List ℝ} (hp : rs.Perm qs) : AsymptoticCore rs ↔ AsymptoticCore qs := by
  have hg : growth rs = growth qs := by
    funext t
    unfold growth
    rw [mean_perm_global hp]
  simp only [AsymptoticCore, hg, mean_perm_global hp, highest_perm hp, multiplicity_perm hp, lead_perm hp]

private theorem core_single (b : ℝ) (hb : 0 < b) : AsymptoticCore [b] := by
  have hh (t : ℝ) : Real.exp (-b*t)*mean [b] t = 1 := by
    rw [(one_clock b t).1, ← Real.exp_add]
    simp
  have hhigh : highest [b] = b := by simp [highest, max_eq_left hb.le]
  have hm : multiplicity [b] = 1 := by simp [multiplicity, hhigh]
  have hl : lead [b] = 1 := by simp [lead, hhigh, hm]
  simp only [AsymptoticCore, hhigh, hm, Nat.sub_self, pow_zero, div_one, hl]
  exact ⟨by simpa only [hh] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)),
    by
      have hg : growth [b] = fun _ => b := funext fun t => (one_clock b t).2
      rw [hg]
      exact tendsto_const_nhds⟩

private theorem core_append_max (rs : List ℝ) (hr : Positive rs) {b : ℝ}
    (hmax : highest rs ≤ b) (hprev : AsymptoticCore rs) : AsymptoticCore (rs++[b]) := by
  have hb : 0 < b := (highest_pos rs hr).trans_le hmax
  have hrnew : Positive (rs++[b]) := ⟨by simp, by
    intro a ha
    obtain ha | ha := List.mem_append.mp ha
    · exact hr.2 a ha
    · exact (List.mem_singleton.mp ha) ▸ hb⟩
  have hhigh : highest (rs++[b]) = b := by rw [highest_snoc rs hb.le, max_eq_right hmax]
  rcases hmax.eq_or_lt with heq | hlt
  · subst b
    have hk := multiplicity_pos rs hr
    have hm : multiplicity (rs++[highest rs])-1 = multiplicity rs := by
      rw [multiplicity_snoc_max rs (highest_pos rs hr).le le_rfl]
      simp [multiplicity]
    have hy : Tendsto (fun t => Real.exp (-highest rs*t)*mean (rs++[highest rs]) t/t^(multiplicity rs))
        atTop (𝓝 (lead (rs++[highest rs]))) := by
      convert repeated_scaled_limit rs hr (lead rs) (multiplicity rs) hk hprev.1 using 1
      rw [lead_snoc_repeat rs hr]
      ring
    have hz := scaled_power_drop (mean rs) (highest rs) (lead rs) (multiplicity rs) hk hprev.1
    have hg := growth_extension_limit rs hr (highest rs) (lead (rs++[highest rs])) (highest rs)
      (multiplicity rs) (highest_pos rs hr) (lead_pos _ hrnew).ne' hy hz hprev.2
    simpa only [AsymptoticCore, hhigh, hm] using And.intro hy hg
  · have hn : b ∉ rs := fun h => (not_lt_of_ge (le_highest rs h)) hlt
    have hm : multiplicity (rs++[b]) = 1 := by
      rw [multiplicity_snoc_max rs hb.le hlt.le, List.count_eq_zero.mpr hn]
    have hC : lead (rs++[b]) = b*laplace (mean rs) b := by
      rw [lead_snoc_fast rs hr hlt, transform rs hr hlt]
      have hl : rs.length-1+1 = rs.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hr.1)
      rw [← mul_div_assoc, ← pow_succ', hl]
    have hy : Tendsto (fun t => Real.exp (-b*t)*mean (rs++[b]) t/t^0) atTop (𝓝 (lead (rs++[b]))) := by
      simpa only [pow_zero, div_one, hC] using fast_scaled_limit rs hr hlt
    have hz : Tendsto (fun t => Real.exp (-b*t)*mean rs t/t^0) atTop (𝓝 0) := by
      simpa only [pow_zero, div_one] using (weighted_decay rs hr.2 hlt).2
    have hg := growth_extension_limit rs hr b (lead (rs++[b])) (highest rs) 0 hb
      (lead_pos _ hrnew).ne' hy hz hprev.2
    simpa only [AsymptoticCore, hhigh, hm, Nat.sub_self] using And.intro hy hg

private theorem highest_le_of_bounds (rs : List ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hbound : ∀ a ∈ rs, a ≤ b) : highest rs ≤ b := by
  induction rs with
  | nil => exact hb
  | cons a rs ih => exact max_le (hbound a (by simp)) (ih fun c hc => hbound c (by simp [hc]))

private theorem asymptotic_core (rs : List ℝ) (hr : Positive rs) : AsymptoticCore rs := by
  classical
  let b := highest rs
  have hb := highest_pos rs hr
  have hm : b ∈ rs := highest_mem rs hb
  let qs := rs.erase b
  have hp : rs.Perm (qs++[b]) := (List.perm_cons_erase hm).trans (by
    simpa [qs] using (List.perm_append_comm : ([b]++rs.erase b).Perm (rs.erase b++[b])))
  apply (core_perm hp).mpr
  by_cases hqs : qs = []
  · simpa only [hqs, List.nil_append] using core_single b hb
  · have hqr : Positive qs := ⟨hqs, fun a ha => hr.2 a (List.mem_of_mem_erase ha)⟩
    have hqb : highest qs ≤ b := highest_le_of_bounds qs hb.le fun a ha =>
      le_highest rs (List.mem_of_mem_erase ha)
    exact core_append_max qs hqr hqb (asymptotic_core qs hqr)
termination_by rs.length
decreasing_by
  classical
  rw [List.length_erase_of_mem hm]
  exact Nat.sub_lt (List.length_pos_iff.mpr hr.1) (by omega)

private theorem window_from_core (rs : List ℝ) (hr : Positive rs) (hc : AsymptoticCore rs)
    (h : ℝ) (hh : 0 < h) : Tendsto (window rs h) atTop (𝓝 (Real.exp (highest rs*h))) := by
  have hshift : Tendsto (fun t : ℝ => t+h) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    exact eventually_atTop.2 ⟨B-h, fun t ht => by linarith⟩
  have hq := (hc.1.comp hshift).div hc.1 (lead_pos rs hr).ne'
  have hp := ((tendsto_inv_atTop_zero.const_mul h).const_add 1).pow (multiplicity rs-1)
  have hlim := (hq.mul hp).mul_const (Real.exp (highest rs*h))
  simp only [div_self (lead_pos rs hr).ne', mul_zero, add_zero, one_pow, mul_one, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def, Pi.div_apply]
  have hlin : 1+h*t⁻¹ = (t+h)/t := by field_simp <;> ring
  rw [hlin, div_pow]
  rw [window]
  simp only [neg_mul, Real.exp_neg, mul_add, Real.exp_add]
  field_simp [ht.ne', (add_pos ht hh).ne', (mean_positive rs hr.2 t ht.le).ne', Real.exp_ne_zero]
  <;> ring

/-- Proof-route replacement: move a maximal clock last. A strict maximum uses the proved Laplace transform; a tie integrates the previous polynomial asymptotic. Drift and scaled-curve ratios give the rate and window limits. The prior manuscript used global partial fractions. -/
theorem asymptotic (rs : List ℝ) (hr : Positive rs) :
    Tendsto (fun t : ℝ => mean rs t /
      (lead rs * t^(multiplicity rs-1) * Real.exp (highest rs*t))) atTop (𝓝 1) ∧
    Tendsto (growth rs) atTop (𝓝 (highest rs)) ∧
    ∀ h : ℝ, 0 < h → Tendsto (window rs h) atTop (𝓝 (Real.exp (highest rs*h))) := by
  have hc := asymptotic_core rs hr
  refine ⟨?_, hc.2, fun h hh => window_from_core rs hr hc h hh⟩
  have hl := hc.1.div_const (lead rs)
  simp only [div_self (lead_pos rs hr).ne'] at hl
  apply hl.congr
  intro t
  simp only [neg_mul, Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
  ring

end HigherYule
