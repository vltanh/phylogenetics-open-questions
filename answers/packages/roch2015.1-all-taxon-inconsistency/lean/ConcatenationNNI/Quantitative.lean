module

public import ConcatenationNNI.Bias

/-! A size-independent first-order gap. The proof places every normalized Fitch profile in
a triangle that is preserved by joining subtrees. Its three vertices give explicit nonnegative
bilinear certificates. This module is a source-reviewed draft; no compiler was run. -/

@[expose] public section

noncomputable section
namespace ConcatenationNNI

private def joinProfile (p q : ℝ) (X Y : Profile) : Profile :=
  ⟨q * X.A * Y.A + X.A * Y.C + X.C * Y.A,
   p * X.B * Y.B + X.B * Y.C + X.C * Y.B,
   p * q * (X.A * Y.B + X.B * Y.A) + X.C * Y.C⟩

private def excess (p q : ℝ) (X : Profile) : ℝ :=
  2 * p * q * (X.A - X.B) - (q - p) * X.C

private def vWeight (p q : ℝ) (X : Profile) : ℝ := excess p q X / (2 * p)

private def wWeight (p : ℝ) (X : Profile) : ℝ := X.C / (2 * p)

theorem profile_normalized (T : Tree) {p q : ℝ} (hpq : p + q = 1) :
    q * (profile T p q).A + p * (profile T p q).B + (profile T p q).C = 1 := by
  have h := stats_mass T p q
  rcases profile_matches_stats T p q with ⟨ha, hb, hc⟩
  simpa only [mass, ha, hb, hc, hpq, one_pow] using h

private theorem weights_sum {p q : ℝ} (X : Profile) (hp : p ≠ 0)
    (hpq : p + q = 1) (hX : q * X.A + p * X.B + X.C = 1) :
    X.B + vWeight p q X + wWeight p X = 1 := by
  have hq : q = 1 - p := by linarith
  subst q
  have hid : X.B + vWeight p (1-p) X + wWeight p X =
      (1-p) * X.A + p * X.B + X.C := by
    unfold vWeight wWeight excess
    field_simp [hp]
    <;> ring
  rw [hid, hX]

private theorem excess_join_identity {p q : ℝ} (X Y : Profile) (hp : p ≠ 0)
    (hpq : p + q = 1) :
    excess p q (joinProfile p q X Y) =
      p * (X.B * vWeight p q Y + vWeight p q X * Y.B) +
      p * (q - p) * (X.B * wWeight p Y + wWeight p X * Y.B) +
      2 * p * (vWeight p q X * vWeight p q Y +
        vWeight p q X * wWeight p Y + wWeight p X * vWeight p q Y) +
      2 * p * (q - p) * wWeight p X * wWeight p Y := by
  have hq : q = 1 - p := by linarith
  subst q
  simp only [joinProfile, vWeight, wWeight, excess]
  field_simp [hp]
  <;> ring

private theorem difference_join_identity {p q : ℝ} (X Y : Profile)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q = 1) :
    (joinProfile p q X Y).A - (joinProfile p q X Y).B =
      (q - p) * (X.B + vWeight p q X + wWeight p X) *
        (Y.B + vWeight p q Y + wWeight p Y) +
      2 * p * (X.B * vWeight p q Y + vWeight p q X * Y.B) +
      (1 / q - (q - p)) * (vWeight p q X * vWeight p q Y +
        vWeight p q X * wWeight p Y + wWeight p X * vWeight p q Y) +
      (3 * p * (q - p) / q) * wWeight p X * wWeight p Y := by
  have hq' : q = 1 - p := by linarith
  subst q
  unfold joinProfile vWeight wWeight excess
  field_simp [hp, hq]
  <;> ring

/-- The preserved triangle inequality for normalized Fitch profiles. -/
theorem profile_excess_nonneg (T : Tree) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (horder : p ≤ q) :
    0 ≤ 2 * p * q * ((profile T p q).A - (profile T p q).B) -
      (q - p) * (profile T p q).C := by
  change 0 ≤ excess p q (profile T p q)
  induction T with
  | tip => simp [profile, excess]
  | join L R ihL ihR =>
      have hBL := (profile_nonneg L hp.le hq.le).2.1
      have hBR := (profile_nonneg R hp.le hq.le).2.1
      have hCL := (profile_nonneg L hp.le hq.le).2.2
      have hCR := (profile_nonneg R hp.le hq.le).2.2
      have hvL : 0 ≤ vWeight p q (profile L p q) :=
        div_nonneg ihL (by positivity)
      have hvR : 0 ≤ vWeight p q (profile R p q) :=
        div_nonneg ihR (by positivity)
      have hwL : 0 ≤ wWeight p (profile L p q) := div_nonneg hCL (by positivity)
      have hwR : 0 ≤ wWeight p (profile R p q) := div_nonneg hCR (by positivity)
      have hdelta : 0 ≤ q - p := sub_nonneg.mpr horder
      change 0 ≤ excess p q (joinProfile p q (profile L p q) (profile R p q))
      rw [excess_join_identity _ _ (ne_of_gt hp) hpq]
      positivity

/-- Every non-singleton subtree amplifies bias by at least the two-leaf amount,
independently of its size and shape. -/
theorem profile_difference_lower (T : Tree) (hT : T ≠ .tip) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (horder : p ≤ q) :
    q - p ≤ (profile T p q).A - (profile T p q).B := by
  cases T with
  | tip => exact False.elim (hT rfl)
  | join L R =>
      have hBL := (profile_nonneg L hp.le hq.le).2.1
      have hBR := (profile_nonneg R hp.le hq.le).2.1
      have hCL := (profile_nonneg L hp.le hq.le).2.2
      have hCR := (profile_nonneg R hp.le hq.le).2.2
      have hvL : 0 ≤ vWeight p q (profile L p q) :=
        div_nonneg (profile_excess_nonneg L hp hq hpq horder) (by positivity)
      have hvR : 0 ≤ vWeight p q (profile R p q) :=
        div_nonneg (profile_excess_nonneg R hp hq hpq horder) (by positivity)
      have hwL : 0 ≤ wWeight p (profile L p q) := div_nonneg hCL (by positivity)
      have hwR : 0 ≤ wWeight p (profile R p q) := div_nonneg hCR (by positivity)
      have hdelta : 0 ≤ q - p := sub_nonneg.mpr horder
      have hq1 : q ≤ 1 := by linarith
      have hbeta : 0 ≤ 1 / q - (q - p) := by
        have h1 : 1 ≤ 1 / q := (le_div_iff₀ hq).2 (by simpa using hq1)
        linarith
      have hsumL := weights_sum (profile L p q) (ne_of_gt hp) hpq
        (profile_normalized L hpq)
      have hsumR := weights_sum (profile R p q) (ne_of_gt hp) hpq
        (profile_normalized R hpq)
      change q - p ≤ (joinProfile p q (profile L p q) (profile R p q)).A -
        (joinProfile p q (profile L p q) (profile R p q)).B
      rw [difference_join_identity _ _ (ne_of_gt hp) (ne_of_gt hq) hpq,
        hsumL, hsumR]
      simp only [mul_one]
      have hrest : 0 ≤
          2 * p * ((profile L p q).B * vWeight p q (profile R p q) +
            vWeight p q (profile L p q) * (profile R p q).B) +
          (1 / q - (q - p)) *
            (vWeight p q (profile L p q) * vWeight p q (profile R p q) +
            vWeight p q (profile L p q) * wWeight p (profile R p q) +
            wWeight p (profile L p q) * vWeight p q (profile R p q)) +
          (3 * p * (q - p) / q) * wWeight p (profile L p q) *
            wWeight p (profile R p q) := by positivity
      linarith

/-- A pointwise lower bound that is independent of the number of leaves. -/
theorem gapDensity_uniform_lower (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * (1 - p) / 2 * (1 - 2 * p)^2 ≤ gapDensity C D p := by
  by_cases hp0 : p = 0
  · simp [hp0, gapDensity]
  by_cases hp1 : p = 1
  · simp [hp1, gapDensity]
  have hp' : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
  have hq' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp.2 hp1)
  have hf : 0 ≤ p * (1 - p) / 2 := by positivity
  by_cases horder : p ≤ 1 - p
  · have hc := profile_difference_lower C hC hp' hq' (by ring) horder
    have hd := profile_difference_lower D hD hp' hq' (by ring) horder
    have hdelta : 0 ≤ 1 - p - p := by linarith
    have hm := mul_le_mul hc hd hdelta (le_trans hdelta hc)
    have hm' : (1 - 2*p)^2 ≤
        ((profile C p (1-p)).A - (profile C p (1-p)).B) *
        ((profile D p (1-p)).A - (profile D p (1-p)).B) := by
      nlinarith only [hm]
    have hh := mul_le_mul_of_nonneg_left hm' hf
    simpa only [gapDensity, mul_assoc] using hh
  · have hrev : 1 - p ≤ p := le_of_not_ge horder
    have hc := profile_difference_lower C hC hq' hp' (by ring) hrev
    have hd := profile_difference_lower D hD hq' hp' (by ring) hrev
    rw [(profile_swap C p (1-p)).1, (profile_swap C p (1-p)).2.1] at hc
    rw [(profile_swap D p (1-p)).1, (profile_swap D p (1-p)).2.1] at hd
    have hdelta : 0 ≤ p - (1-p) := by linarith
    have hm := mul_le_mul hc hd hdelta (le_trans hdelta hc)
    have hm' : (1 - 2*p)^2 ≤
        ((profile C p (1-p)).A - (profile C p (1-p)).B) *
        ((profile D p (1-p)).A - (profile D p (1-p)).B) := by
      nlinarith only [hm]
    have hh := mul_le_mul_of_nonneg_left hm' hf
    simpa only [gapDensity, mul_assoc] using hh

theorem baseline_integral :
    (∫ p in (0 : ℝ)..1, p * (1-p) / 2 * (1-2*p)^2) = 1/60 := by
  let F : ℝ → ℝ := fun x => x^2/4 - 5*x^3/6 + x^4 - 2*x^5/5
  have hderiv (x : ℝ) : HasDerivAt F (x * (1-x) / 2 * (1-2*x)^2) x := by
    convert (((((hasDerivAt_id x).pow 2).div_const 4).sub
      ((((hasDerivAt_id x).pow 3).const_mul 5).div_const 6)).add
      ((hasDerivAt_id x).pow 4)).sub
      ((((hasDerivAt_id x).pow 5).const_mul 2).div_const 5) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hc : Continuous (fun x : ℝ => x * (1-x) / 2 * (1-2*x)^2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hc.intervalIntegrable (0 : ℝ) 1)
  norm_num [F] at h
  exact h

/-- The first-order coefficient is at least 1/60 for every pair of non-singleton
attached subtrees, with no dependence on their sizes. -/
theorem firstOrderGap_ge_one_sixtieth (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip) :
    (1 : ℝ) / 60 ≤ firstOrderGap C D := by
  rw [← baseline_integral]
  unfold firstOrderGap
  have hc : Continuous (fun x : ℝ => x * (1-x) / 2 * (1-2*x)^2) := by fun_prop
  exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hc.intervalIntegrable 0 1) ((gapDensity_continuous C D).intervalIntegrable 0 1)
    (fun p hp => gapDensity_uniform_lower C D hC hD hp)

/-- The universal bound is attained by two cherries, recovering the six-leaf coefficient. -/
theorem cherries_firstOrderGap :
    firstOrderGap (.join .tip .tip) (.join .tip .tip) = (1 : ℝ) / 60 := by
  rw [← baseline_integral]
  unfold firstOrderGap
  apply intervalIntegral.integral_congr
  intro p _
  simp only [gapDensity, profile]
  ring

end ConcatenationNNI
