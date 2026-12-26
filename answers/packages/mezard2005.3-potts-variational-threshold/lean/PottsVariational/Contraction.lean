module

public import PottsVariational.Model

@[expose] public section

namespace PottsVariational

open Set

private theorem entropy_continuous (q : ℕ) (hq : 2 ≤ q) : Continuous (entropyCurve q) := by
  have hq1 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq2 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have heq (x : ℝ) : entropyCurve q x =
      ((q : ℝ)*x * Real.log ((q : ℝ)*x)) / q +
      ((q : ℝ)*(1-x)/((q : ℝ)-1) * Real.log ((q : ℝ)*(1-x)/((q : ℝ)-1))) *
        (((q : ℝ)-1)/q) := by
    unfold entropyCurve
    field_simp
  have hfirst := Real.continuous_mul_log.comp
    (show Continuous (fun x : ℝ => (q : ℝ)*x) by fun_prop)
  have hlast := Real.continuous_mul_log.comp
    (show Continuous (fun x : ℝ => (q : ℝ)*(1-x)/((q : ℝ)-1)) by fun_prop)
  convert (hfirst.div_const (q : ℝ)).add (hlast.mul (continuous_const (y := ((q : ℝ)-1)/q))) using 1
  exact funext heq

private noncomputable def entropySlope (q : ℕ) (x : ℝ) : ℝ :=
  Real.log ((q : ℝ)*x) - Real.log ((q : ℝ)*(1-x)/((q : ℝ)-1))

private theorem entropy_derivative (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (entropyCurve q) (entropySlope q x) x := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hq1 : 0 < (q : ℝ)-1 := by linarith
  have hl : 0 < (q : ℝ)*x := mul_pos hq0 hx.1
  have hr : 0 < (q : ℝ)*(1-x)/((q : ℝ)-1) :=
    div_pos (mul_pos hq0 (sub_pos.mpr hx.2)) hq1
  have h1 := (hasDerivAt_id x).const_mul (q : ℝ)
  have h2 := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (q : ℝ)).div_const
    ((q : ℝ)-1)
  have h3 := (Real.hasDerivAt_log hl.ne').comp x h1
  have h4 := (Real.hasDerivAt_log hr.ne').comp x h2
  have h := ((hasDerivAt_id x).mul h3).add
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul h4)
  convert h using 1
  · rfl
  · simp only [entropySlope, Function.comp_apply, id_eq, Pi.sub_apply, one_mul, zero_sub]
    field_simp [hq0.ne', hq1.ne', hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring

private theorem entropy_slope_derivative (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (entropySlope q) (1 / (x*(1-x))) x := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hq1 : 0 < (q : ℝ)-1 := by linarith
  have hl : 0 < (q : ℝ)*x := mul_pos hq0 hx.1
  have hr : 0 < (q : ℝ)*(1-x)/((q : ℝ)-1) :=
    div_pos (mul_pos hq0 (sub_pos.mpr hx.2)) hq1
  have h1 := (hasDerivAt_id x).const_mul (q : ℝ)
  have h2 := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (q : ℝ)).div_const
    ((q : ℝ)-1)
  have h := ((Real.hasDerivAt_log hl.ne').comp x h1).sub ((Real.hasDerivAt_log hr.ne').comp x h2)
  convert h using 1
  · rfl
  · field_simp [hq0.ne', hq1.ne', hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring

theorem negative_discriminant_curvature (q k : ℕ) (lam : ℝ) (hk : 2 ≤ k)
    (hlam : 0 < lam) (hd : curvatureDiscriminant q k lam < 0) (x : ℝ) :
    let a := (1-lam)/(q : ℝ)
    0 < (a + lam*x)*(1-(a+lam*x)) - (k : ℝ)*lam^2*x*(1-x) := by
  let a := (1-lam)/(q : ℝ)
  let A := ((k : ℝ)-1)*lam^2
  let B := lam*(1-2*a-(k : ℝ)*lam)
  let C := a*(1-a)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : 0 < A := mul_pos (by linarith) (pow_pos hlam _)
  have hdisc : 0 < 4*A*C-B^2 := by
    have he : 4*A*C-B^2 = -lam^2*curvatureDiscriminant q k lam := by
      dsimp [A, B, C, a, curvatureDiscriminant]
      ring
    rw [he]
    rw [neg_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos hlam 2) hd)
  have hsq : 4*A*(A*x^2+B*x+C) = (2*A*x+B)^2+(4*A*C-B^2) := by ring
  have hh : 0 < A*x^2+B*x+C := by
    have hp : 0 < 4*A*(A*x^2+B*x+C) := by rw [hsq]; positivity
    exact pos_of_mul_pos_right hp (by positivity)
  change 0 < (a + lam*x)*(1-(a+lam*x)) - (k : ℝ)*lam^2*x*(1-x)
  convert hh using 1
  dsimp [A, B, C]
  ring

theorem negative_discriminant_contracts (q k : ℕ) (lam : ℝ) (hq : 2 ≤ q)
    (hk : 2 ≤ k) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hd : curvatureDiscriminant q k lam < 0) :
    entropyContracts q k lam := by
  let u : ℝ := 1/q
  let a : ℝ := (1-lam)/q
  let y (x : ℝ) : ℝ := a+lam*x
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := (div_lt_one hq0).mpr (by linarith)
  have ha0 : 0 < a := div_pos (sub_pos.mpr hlam.2) hq0
  have hal : a+lam < 1 := by
    have ha := (div_lt_iff₀ hq0).mpr (show 1-lam < (1-lam)*(q : ℝ) by
      have hh := mul_pos (sub_pos.mpr hlam.2) (show 0 < (q : ℝ)-1 by linarith)
      linarith)
    exact show (1-lam)/q+lam < 1 by linarith
  have hy (x : ℝ) (hx : x ∈ Icc u 1) : y x ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨add_pos_of_pos_of_nonneg ha0 (mul_nonneg hlam.1.le (hu0.le.trans hx.1)),
      (add_le_add_right (mul_le_of_le_one_right hlam.1.le hx.2) a).trans_lt (by linarith)⟩
  let R (x : ℝ) : ℝ := lam^2*x*(1-x)/(y x*(1-y x))
  have hden (x : ℝ) (hx : x ∈ Icc u 1) : 0 < y x*(1-y x) :=
    mul_pos (hy x hx).1 (sub_pos.mpr (hy x hx).2)
  have hcont : ContinuousOn R (Icc u 1) := by
    apply ContinuousOn.div
    · fun_prop
    · unfold y
      fun_prop
    · exact fun x hx => (hden x hx).ne'
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, le_rfl, hu1.le⟩ hcont
  let r := R z
  have hupper (x : ℝ) (hx : x ∈ Icc u 1) : R x ≤ r := hmax hx
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkr : (k : ℝ)*r < 1 := by
    change (k : ℝ)*(lam^2*z*(1-z)/(y z*(1-y z))) < 1
    rw [← mul_div_assoc, div_lt_one (hden z hz)]
    have hh := negative_discriminant_curvature q k lam hk hlam.1 hd z
    dsimp [a, y] at *
    linarith
  let F (x : ℝ) : ℝ := r*entropyCurve q x-entropyCurve q (y x)
  let F' (x : ℝ) : ℝ := r*entropySlope q x-lam*entropySlope q (y x)
  have hY (x : ℝ) : HasDerivAt y lam x := by
    unfold y
    simpa using ((hasDerivAt_id x).const_mul lam).const_add a
  have hF (x : ℝ) (hx : x ∈ Icc u 1) (hx1 : x < 1) : HasDerivAt F (F' x) x := by
    have hxd : x ∈ Ioo (0 : ℝ) 1 := ⟨hu0.trans_le hx.1, hx1⟩
    have hout := (entropy_derivative q hq (hy x hx)).comp x (hY x)
    unfold F F'
    convert ((entropy_derivative q hq hxd).const_mul r).sub hout using 1
    · rfl
    · ring
  have hF' (x : ℝ) (hx : x ∈ Icc u 1) (hx1 : x < 1) :
      HasDerivAt F' (r/(x*(1-x))-lam^2/(y x*(1-y x))) x := by
    have hxd : x ∈ Ioo (0 : ℝ) 1 := ⟨hu0.trans_le hx.1, hx1⟩
    have hout := (entropy_slope_derivative q hq (hy x hx)).comp x (hY x)
    unfold F'
    convert ((entropy_slope_derivative q hq hxd).const_mul r).sub (hout.const_mul lam) using 1
    · rfl
    · ring
  have hcrit (x : ℝ) (hx : x ∈ Icc u 1) (hx1 : x < 1) :
      0 ≤ r/(x*(1-x))-lam^2/(y x*(1-y x)) := by
    have hprod : 0 < x*(1-x) := mul_pos (hu0.trans_le hx.1) (sub_pos.mpr hx1)
    have hh := (div_le_iff₀ (hden x hx)).mp (hupper x hx)
    apply sub_nonneg.mpr
    exact (div_le_div_iff₀ (hden x hx) hprod).mpr (by simpa only [mul_assoc] using hh)
  have hyu : y u = u := by
    dsimp [y, a, u]
    ring
  have hlog1 : (q : ℝ)*u = 1 := by dsimp [u]; field_simp
  have hlog2 : (q : ℝ)*(1-u)/((q : ℝ)-1) = 1 := by
    dsimp [u]
    field_simp [show (q : ℝ)-1 ≠ 0 by linarith]
  have hbase0 : F u = 0 := by simp [F, hyu, entropyCurve, hlog1, hlog2]
  have hbase1 : F' u = 0 := by simp [F', hyu, entropySlope, hlog1, hlog2]
  have hycont : Continuous y := by unfold y; fun_prop
  have hFcont : Continuous F :=
    (((entropy_continuous q hq).const_mul r).sub ((entropy_continuous q hq).comp hycont))
  have hFconv : ConvexOn ℝ (Icc u 1) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u 1) hFcont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF x ⟨hx.1.le, hx.2.le⟩ hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF' x ⟨hx.1.le, hx.2.le⟩ hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hcrit x ⟨hx.1.le, hx.2.le⟩ hx.2
  refine ⟨r, hkr, fun x hx => ?_⟩
  have hu : u ∈ Icc u 1 := ⟨le_rfl, hu1.le⟩
  have hd0 : HasDerivAt F 0 u := hbase1 ▸ hF u hu hu1
  have h := hFconv.le_slope_of_hasDerivAt hu ⟨hx.1.le, hx.2⟩ hx.1 hd0
  rw [slope_def_field, hbase0, sub_zero] at h
  have hf0 : 0 ≤ F x := by simpa using (le_div_iff₀ (sub_pos.mpr hx.1)).mp h
  exact sub_nonneg.mp hf0

end PottsVariational
