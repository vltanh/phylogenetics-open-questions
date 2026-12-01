import RatioCrossings.Defs

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RatioCrossings

lemma admissible_bounds {a b : ℝ} (h : Admissible a b) :
    0 < a ∧ b < 1 ∧ 0 < 1-b ∧ 0 < 1+b := by
  rcases h with ⟨hb, hba, ha⟩
  constructor
  · exact lt_trans hb hba
  constructor
  · exact lt_trans hba ha
  constructor <;> linarith

lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh x)^2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (ne_of_gt (Real.cosh_pos x))
  convert h using 1
  · ext t
    exact Real.tanh_eq_sinh_div_cosh t
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp <;> ring

lemma tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_hasDerivAt_pos hasDerivAt_tanh
  intro x
  linarith [Real.tanh_sq_lt_one x]

lemma tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa using tanh_strictMono hx

lemma hasDerivAt_step (a x : ℝ) :
    HasDerivAt (step a) (a^2 - (step a x)^2) x := by
  convert ((hasDerivAt_tanh (a*x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul a using 1
  · rfl
  · dsimp [step]
    ring

lemma hasDerivAt_logCoshCurve (a x : ℝ) :
    HasDerivAt (logCoshCurve a) (1 + step a x) x := by
  have hc := (Real.hasDerivAt_cosh (a*x)).comp x ((hasDerivAt_id x).const_mul a)
  have hl := hc.log (ne_of_gt (Real.cosh_pos (a*x)))
  convert (hasDerivAt_id x).add hl using 1
  · rfl
  · simp [step, Real.tanh_eq_sinh_div_cosh]
    ring

lemma curve_continuous (a : ℝ) : Continuous (logCoshCurve a) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_logCoshCurve a x).continuousAt

lemma curve_contDiff (a : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (logCoshCurve a) := by
  exact contDiff_id.add ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).log
    fun x => ne_of_gt (Real.cosh_pos (a*x)))

lemma curve_derivative_lower {a : ℝ} (ha : 0 < a) (x : ℝ) :
    1-a < 1 + step a x := by
  have ht := Real.neg_one_lt_tanh (a*x)
  dsimp [step]
  nlinarith

lemma curve_strictMono {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictMono (logCoshCurve a) := by
  apply strictMono_of_hasDerivAt_pos (hasDerivAt_logCoshCurve a)
  intro x
  linarith [curve_derivative_lower ha x]

@[simp] lemma curve_zero (a : ℝ) : logCoshCurve a 0 = 0 := by
  simp [logCoshCurve]

lemma curve_linear_bound {a : ℝ} (ha : 0 < a) :
    (∀ x, 0 ≤ x → (1-a)*x ≤ logCoshCurve a x) ∧
    (∀ x, x ≤ 0 → logCoshCurve a x ≤ (1-a)*x) := by
  have hm : StrictMono (fun x => logCoshCurve a x - (1-a)*x) := by
    apply strictMono_of_hasDerivAt_pos
      (fun x => (hasDerivAt_logCoshCurve a x).sub ((hasDerivAt_id x).const_mul (1-a)))
    intro x
    linarith [curve_derivative_lower ha x]
  constructor
  · intro x hx
    have hh := hm.monotone hx
    simp only [curve_zero, mul_zero, sub_zero] at hh
    linarith
  · intro x hx
    have hh := hm.monotone hx
    simp only [curve_zero, mul_zero, sub_zero] at hh
    linarith

lemma curve_surjective {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Function.Surjective (logCoshCurve a) := by
  intro y
  have hd : 0 < 1-a := by linarith
  let t := y / (1-a)
  obtain ⟨hpos, hneg⟩ := curve_linear_bound ha
  have hleft : logCoshCurve a (min 0 t) ≤ y := by
    by_cases ht : 0 ≤ t
    · rw [min_eq_left ht, curve_zero]
      have : 0 ≤ y / (1-a) := ht
      simpa using (le_div_iff₀ hd).mp this
    · rw [min_eq_right (le_of_not_ge ht)]
      have h := hneg t (le_of_not_ge ht)
      have he : (1-a)*t = y := by dsimp [t]; field_simp [ne_of_gt hd] <;> ring
      simpa [he] using h
  have hright : y ≤ logCoshCurve a (max 0 t) := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]
      have h := hpos t ht
      have he : (1-a)*t = y := by dsimp [t]; field_simp [ne_of_gt hd] <;> ring
      simpa [he] using h
    · rw [max_eq_left (le_of_not_ge ht), curve_zero]
      have : y / (1-a) ≤ 0 := le_of_not_ge ht
      simpa using (div_le_iff₀ hd).mp this
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (min_le_max : min 0 t ≤ max 0 t)
    (curve_continuous a).continuousOn ⟨hleft, hright⟩
  exact ⟨x, hx⟩

noncomputable def curveIso (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : ℝ ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono (logCoshCurve a)
    (curve_strictMono ha ha1)) (curve_surjective ha ha1)

lemma invFun_eq_curveIso {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Function.invFun (logCoshCurve a) = (curveIso a ha ha1).symm := by
  apply Function.invFun_eq_of_injective_of_rightInverse
    (curve_strictMono ha ha1).injective
  exact (curveIso a ha ha1).apply_symm_apply

lemma transport_equation {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    logCoshCurve b (transport a b x) = logCoshCurve a x := by
  exact Function.rightInverse_invFun (curve_surjective h.1 (admissible_bounds h).2.1) _

@[simp] lemma transport_zero {a b : ℝ} (h : Admissible a b) : transport a b 0 = 0 := by
  apply (curve_strictMono h.1 (admissible_bounds h).2.1).injective
  simp [transport_equation h]

lemma transport_contDiff {a b : ℝ} (h : Admissible a b) {n : ℕ∞ω} :
    ContDiff ℝ n (transport a b) := by
  let e := (curveIso b h.1 (admissible_bounds h).2.1).toHomeomorph
  have he : ContDiff ℝ n (e.symm : ℝ → ℝ) := by
    apply e.contDiff_symm_deriv
      (f' := fun y => 1 + step b y)
    · intro y
      exact ne_of_gt (lt_trans (admissible_bounds h).2.2.1 (curve_derivative_lower h.1 y))
    · exact hasDerivAt_logCoshCurve b
    · exact curve_contDiff b
  have hrepr : transport a b = fun x => e.symm (logCoshCurve a x) := by
    funext x
    simp only [transport, invFun_eq_curveIso h.1 (admissible_bounds h).2.1]
    rfl
  rw [hrepr]
  exact he.comp (curve_contDiff a)

lemma hasDerivAt_transport {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (transport a b) (speed a b x) x := by
  let e := (curveIso b h.1 (admissible_bounds h).2.1).toHomeomorph
  have hi : HasDerivAt (e.symm : ℝ → ℝ)
      (1 + step b (e.symm (logCoshCurve a x)))⁻¹ (logCoshCurve a x) := by
    apply (hasDerivAt_logCoshCurve b _).of_local_left_inverse
      (e.symm.continuous.continuousAt)
    · exact ne_of_gt (lt_trans (admissible_bounds h).2.2.1 (curve_derivative_lower h.1 _))
    · exact Filter.Eventually.of_forall e.apply_symm_apply
  have hrepr : (e.symm : ℝ → ℝ) = Function.invFun (logCoshCurve b) :=
    (invFun_eq_curveIso h.1 (admissible_bounds h).2.1).symm
  convert hi.comp x (hasDerivAt_logCoshCurve a x) using 1
  · ext t
    simp [transport, hrepr]
  · simp [speed, transport, hrepr, div_eq_mul_inv, mul_comm]

lemma transport_bounds {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    x < transport a b x ∧ transport a b x < (a/b)*x := by
  have hb := h.1
  have ha := (admissible_bounds h).1
  have hm := curve_strictMono hb (admissible_bounds h).2.1
  have hax : 0 < a*x := mul_pos ha hx
  have hbx : 0 < b*x := mul_pos hb hx
  have hcosh : Real.cosh (b*x) < Real.cosh (a*x) := by
    apply Real.cosh_lt_cosh.mpr
    rw [abs_of_pos hbx, abs_of_pos hax]
    exact mul_lt_mul_of_pos_right h.2.1 hx
  constructor
  · apply hm.lt_iff_lt.mp
    rw [transport_equation h]
    dsimp [logCoshCurve]
    linarith [Real.log_lt_log (Real.cosh_pos (b*x)) hcosh]
  · apply hm.lt_iff_lt.mp
    rw [transport_equation h]
    have hcancel : b*((a/b)*x) = a*x := by field_simp [ne_of_gt h.1] <;> ring
    have hx' : x < (a/b)*x := by
      have : 1 < a/b := (one_lt_div hb).mpr h.2.1
      nlinarith
    simp only [logCoshCurve, hcancel]
    linarith

lemma transport_pos {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    0 < transport a b x := lt_trans hx (transport_bounds h hx).1

lemma step_transport_bounds {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    0 < step b (transport a b x) ∧ step b (transport a b x) < b ∧
      step b (transport a b x) < step a x := by
  have hy := transport_pos h hx
  have ha := (admissible_bounds h).1
  have harg : b*transport a b x < a*x := by
    have hh := mul_lt_mul_of_pos_left (transport_bounds h hx).2 h.1
    have hc : b*((a/b)*x) = a*x := by field_simp [ne_of_gt h.1] <;> ring
    simpa [hc] using hh
  have htb := tanh_pos (mul_pos h.1 hy)
  have hta := tanh_pos (mul_pos ha hx)
  constructor
  · exact mul_pos h.1 htb
  constructor
  · simpa only [step, mul_one] using
      mul_lt_mul_of_pos_left (Real.tanh_lt_one (b*transport a b x)) h.1
  · dsimp [step]
    have ht := tanh_strictMono harg
    have hp1 := mul_pos (sub_pos.mpr h.2.1) hta
    have hp2 := mul_pos h.1 (sub_pos.mpr ht)
    nlinarith

lemma speed_gt_one {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    1 < speed a b x := by
  obtain ⟨hz, _, hza⟩ := step_transport_bounds h hx
  exact (one_lt_div (by linarith : 0 < 1 + step b (transport a b x))).mpr (by linarith)

@[simp] lemma speed_zero {a b : ℝ} (h : Admissible a b) : speed a b 0 = 1 := by
  simp [speed, transport_zero h, step]

@[simp] lemma curvature_zero {a b : ℝ} (h : Admissible a b) :
    curvature a b 0 = a^2-b^2 := by
  simp [curvature, speed_zero h, transport_zero h, step]

lemma curvature_zero_pos {a b : ℝ} (h : Admissible a b) : 0 < curvature a b 0 := by
  rw [curvature_zero h]
  nlinarith [h.1, h.2.1, (admissible_bounds h).1]

lemma speed_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (speed a b) (curvature a b x) x := by
  have hz : 1 + step b (transport a b x) ≠ 0 :=
    ne_of_gt (lt_trans (admissible_bounds h).2.2.1 (curve_derivative_lower h.1 _))
  have hh := ((hasDerivAt_step a x).const_add 1).div
    (((hasDerivAt_step b (transport a b x)).comp x (hasDerivAt_transport h x)).const_add 1) hz
  convert hh using 1
  · rfl
  · dsimp [curvature, speed]
    field_simp <;> ring

end RatioCrossings
