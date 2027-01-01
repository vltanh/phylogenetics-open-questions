module

public import ReversibleGamma.Defs
public import ReversibleGamma.Analysis

@[expose] public noncomputable section

namespace ReversibleGamma

private theorem grid_rolle {f d : ℝ → ℝ} (hd : DerivOnRay f d) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (he : f x = f y) : ∃ t ∈ Set.Ioo x y, d t = 0 :=
  exists_hasDerivAt_eq_zero hxy
    (fun t ht => (hd t (hx.trans ht.1)).continuousAt.continuousWithinAt) he
    (fun t ht => hd t (hx.trans ht.1.le))

/-- Rolle's theorem applied to the difference of the scaled increments of `F`
and then to the ratio `f t / f (A*t)`, where `f` is the derivative of `F`. -/
private theorem grid_critical {F f L : ℝ → ℝ} {A B x y z : ℝ}
    (hF : DerivOnRay F f) (hf : DerivOnRay f (fun t => f t * L t))
    (hp : ∀ t, 0 ≤ t → 0 < f t) (hA : 0 < A) (hB : 0 < B)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (ex : F (A*x) - F 0 = B * (F x - F 0)) (ey : F (A*y) - F 0 = B * (F y - F 0))
    (ez : F (A*z) - F 0 = B * (F z - F 0)) :
    ∃ u v, 0 < u ∧ u < v ∧ L u = A * L (A*u) ∧ L v = A * L (A*v) := by
  let G := fun t => F (A*t) - F 0 - B * (F t - F 0)
  let R := fun t => f t / f (A*t)
  have dG : DerivOnRay G (fun t => f (A*t)*A - B*f t) := by
    intro t ht
    have hh := (hF _ (mul_nonneg hA.le ht)).comp t (hasDerivAt_const_mul A)
    exact (hh.sub_const (F 0)).sub (((hF t ht).sub_const (F 0)).const_mul B)
  have dR : DerivOnRay R (fun t => R t * (L t - A * L (A*t))) := by
    intro t ht
    have hat := mul_nonneg hA.le ht
    have hne := (hp _ hat).ne'
    have hh := (hf _ hat).comp t (hasDerivAt_const_mul A)
    convert (hf t ht).fun_div hh hne using 1
    · rfl
    dsimp only [Function.comp_apply, R]
    field_simp
  have first {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (gu : G u = 0) (gv : G v = 0) :
      ∃ t ∈ Set.Ioo u v, R t = A/B := by
    obtain ⟨t, ht, he⟩ := grid_rolle dG hu huv (gu.trans gv.symm)
    refine ⟨t, ht, (div_eq_div_iff (hp _ (mul_nonneg hA.le (hu.trans ht.1.le))).ne' hB.ne').mpr ?_⟩
    linarith only [he]
  have second {u v : ℝ} (hu : 0 < u) (huv : u < v) (eu : R u = A/B) (ev : R v = A/B) :
      ∃ t ∈ Set.Ioo u v, L t = A * L (A*t) := by
    obtain ⟨t, ht, he⟩ := grid_rolle dR hu.le huv (eu.trans ev.symm)
    have ht' := (hu.trans ht.1).le
    have hpos : 0 < R t := div_pos (hp t ht') (hp _ (mul_nonneg hA.le ht'))
    exact ⟨t, ht, sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hpos.ne')⟩
  obtain ⟨a, ha, ea⟩ := first le_rfl hx (by simp [G]) (sub_eq_zero.mpr ex)
  obtain ⟨b, hb, eb⟩ := first hx.le hy (sub_eq_zero.mpr ex) (sub_eq_zero.mpr ey)
  obtain ⟨c, hc, ec⟩ := first (hx.trans hy).le hz (sub_eq_zero.mpr ey) (sub_eq_zero.mpr ez)
  obtain ⟨u, hu, eu⟩ := second ha.1 (ha.2.trans hb.1) ea eb
  obtain ⟨v, hv, ev⟩ := second (hx.trans hb.1) (hb.2.trans hc.1) eb ec
  exact ⟨u, v, ha.1.trans hu.1, hu.2.trans hv.1, eu, ev⟩

private def gridH (α a c D u : ℝ) := (a-c*D*u^α) / (1+D*u^α)

private theorem grid_speed_deriv {α b D : ℝ} (hD : 0 ≤ D) :
    DerivOnRay (speed α b D) (fun t =>
      speed α b D t * (gridH α (α*b-1) (α+1) D (1+t) / (1+t))) := by
  intro t ht
  have hu : 0 < 1+t := by positivity
  have hh : HasDerivAt (speed α b D) (-bend α b D t) t := by
    simpa only [neg_neg] using (neg_speed_deriv (a := α) (b := b) hD t ht).fun_neg
  convert hh using 1
  unfold bend score gridH width
  rw [Real.rpow_neg hu.le]
  field_simp
  ring

private def gridEquation (α a c D A t : ℝ) : Prop :=
  let u := 1+t
  let v := 1+A*t
  (A-1)*(a-c*D*v^α) = v*(a+c)*D*(u^α/(1+D*u^α))*((v/u)^α-1)

private theorem grid_equation {α a c D A t : ℝ} (hD : 0 ≤ D) (hA : 0 < A) (ht : 0 < t)
    (he : gridH α a c D (1+t) / (1+t) = A * (gridH α a c D (1+A*t) / (1+A*t))) :
    gridEquation α a c D A t := by
  let u := 1+t
  let v := 1+A*t
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  let H := gridH α a c D
  have hh : v * (H u - H v) = (A-1) * H v := by
    change H u / u = A * (H v / v) at he
    rw [← mul_div_assoc] at he
    have hm := (div_eq_div_iff hu.ne' hv.ne').mp he
    rw [mul_assoc, mul_comm (H v), ← mul_assoc, show A*u = v+(A-1) by unfold u v; ring] at hm
    linarith only [hm]
  change (A-1)*(a-c*D*v^α) = v*(a+c)*D*(u^α/(1+D*u^α))*((v/u)^α-1)
  rw [Real.div_rpow hv.le hu.le]
  unfold H gridH at hh
  field_simp at hh ⊢
  linarith only [hh]

/-- When the invariant fractions differ, the left side of the critical point
equation decreases and the right side increases along the positive ray. -/
private theorem grid_unique {α a c D A x y : ℝ} (hα : 0 < α) (hc : 0 < c) (hac : 0 < a+c)
    (hD : 0 < D) (hA : 1 < A) (hx : 0 < x) (hy : x < y)
    (ex : gridEquation α a c D A x) (ey : gridEquation α a c D A y) : False := by
  let u := 1+x
  let v := 1+A*x
  let U := 1+y
  let V := 1+A*y
  have hA' := zero_lt_one.trans hA
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have huU : u < U := by unfold u U; gcongr
  have hvV : v < V := by unfold v V; gcongr
  have hU := hu.trans huU
  have hp := Real.rpow_lt_rpow hu.le huU hα
  have hq := Real.rpow_lt_rpow hv.le hvV hα
  have hs : u^α/(1+D*u^α) < U^α/(1+D*U^α) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hp]
  have hratio : v/u < V/U := by
    apply (div_lt_div_iff₀ hu hU).mpr
    unfold v u U V
    linarith only [mul_pos (sub_pos.mpr hA) (sub_pos.mpr hy)]
  have hstart : 1 < v/u := by
    apply (one_lt_div hu).mpr
    unfold v u
    linarith only [mul_pos (sub_pos.mpr hA) hx]
  have hr := Real.rpow_lt_rpow (zero_le_one.trans hstart.le) hratio hα
  have hpos := sub_pos.mpr (Real.one_lt_rpow hstart hα)
  have decrease : (A-1)*(a-c*D*V^α) < (A-1)*(a-c*D*v^α) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hq (mul_pos hc hD)) _)
      (sub_pos.mpr hA)
  have increase : v*(a+c)*D*(u^α/(1+D*u^α))*((v/u)^α-1) <
      V*(a+c)*D*(U^α/(1+D*U^α))*((V/U)^α-1) := by
    gcongr
  exact decrease.not_gt (ex.trans_lt (increase.trans_eq ey.symm))

private theorem grid_ordered (r s : Rates) {x y z u v w A B : ℝ} (ho : s.p ≤ r.p)
    (hx : 0 < x) (hy : x < y) (hz : y < z) (hu : 0 < u) (hv : u < v) (hw : v < w)
    (ha : 1 < A) (hb : 1 < B)
    (e₁ : ratePair r A x = ratePair s B u) (e₂ : ratePair r A y = ratePair s B v)
    (e₃ : ratePair r A z = ratePair s B w) : r = s := by
  let b := 1/s.shape
  let D := (r.p-s.p)/(1-r.p)
  let F := warp r.shape b D
  let K := ((1-s.p)/(1-r.p))^(-b)
  have hα := r.shape_pos
  have hβ : 0 < b := one_div_pos.mpr s.shape_pos
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr ho) (sub_pos.mpr r.mass_lt_one).le
  have hA := zero_lt_one.trans ha
  have hB := zero_lt_one.trans hb
  have h0 : F 0 = K*(1+0) := warp_match r s le_rfl (by simp [survival])
  have matchPair {t q : ℝ} (hq : 0 < q) (e : ratePair r A t = ratePair s B q) :
      F (A*t) - F 0 = B * (F t - F 0) := by
    have h₁ : F t = K*(1+q) := warp_match r s hq.le (congrArg Prod.fst e)
    have h₂ : F (A*t) = K*(1+B*q) := warp_match r s (mul_pos hB hq).le (congrArg Prod.snd e)
    rw [h₁, h₂, h0]
    ring
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < speed r.shape b D t := by
    have := width_pos (a := r.shape) hD ht
    unfold speed
    positivity
  obtain ⟨i, j, hi, hj, ei, ej⟩ := grid_critical (warp_deriv hD) (grid_speed_deriv hD) hp
    hA hB hx hy hz (matchPair hu e₁) (matchPair (hu.trans hv) e₂)
    (matchPair ((hu.trans hv).trans hw) e₃)
  have qi := grid_equation hD hA hi ei
  have qj := grid_equation hD hA (hi.trans hj) ej
  have hzero : D = 0 := by
    by_contra hn
    exact grid_unique hα (by positivity) (by linarith only [hα, mul_pos hα hβ])
      (lt_of_le_of_ne hD (Ne.symm hn)) ha hi hj qi qj
  have hprod : r.shape*b = 1 := by
    simp only [gridEquation, hzero, mul_zero, zero_mul, sub_zero] at qi
    exact sub_eq_zero.mp ((mul_eq_zero.mp qi).resolve_left (sub_pos.mpr ha).ne')
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right
    (sub_pos.mpr r.mass_lt_one).ne')
  have heq' : r.shape = s.shape := by
    unfold b at hprod
    field_simp [s.shape_pos.ne'] at hprod
    exact hprod
  cases r
  cases s
  congr

/-- The two by three grid of Chai and Housworth, with unknown spacing in both models.  Paper `lem:grid`. -/
theorem grid_rates (r s : Rates) {x y z u v w A B : ℝ}
    (hx : 0 < x) (hy : x < y) (hz : y < z) (hu : 0 < u) (hv : u < v) (hw : v < w)
    (ha : 1 < A) (hb : 1 < B)
    (e₁ : ratePair r A x = ratePair s B u) (e₂ : ratePair r A y = ratePair s B v)
    (e₃ : ratePair r A z = ratePair s B w) : r = s := by
  rcases le_total s.p r.p with ho | ho
  · exact grid_ordered r s ho hx hy hz hu hv hw ha hb e₁ e₂ e₃
  · exact (grid_ordered s r ho hu hv hw hx hy hz hb ha e₁.symm e₂.symm e₃.symm).symm

end ReversibleGamma
