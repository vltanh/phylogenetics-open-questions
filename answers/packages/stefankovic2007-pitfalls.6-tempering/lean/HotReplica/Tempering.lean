module
public import HotReplica.Trajectories

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace HotReplica

variable {X : Type*} [MeasurableSpace X]

theorem tempered_mass_upper (m : Measure X) (ell q : X → ℝ)
    {beta U : ℝ} {C : Set X} (hbeta : 0 ≤ beta) (hC : MeasurableSet C)
    (hq : ∀ x, 0 ≤ q x) (hU : ∀ x ∈ C, ell x ≤ U)
    (hqInt : IntegrableOn q C m)
    (hfInt : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) C m) :
    temperedMass m ell q beta C ≤ Real.exp (beta * U) * ∫ x in C, q x ∂m := by
  calc
    temperedMass m ell q beta C ≤ ∫ x in C, Real.exp (beta * U) * q x ∂m := by
      apply setIntegral_mono_on hfInt (hqInt.const_mul _) hC
      intro x hx
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hU x hx) hbeta)) (hq x)
    _ = Real.exp (beta * U) * ∫ x in C, q x ∂m := integral_const_mul _ _

theorem tempered_mass_lower (m : Measure X) (ell q : X → ℝ)
    {beta L : ℝ} {D : Set X} (hbeta : 0 ≤ beta) (hD : MeasurableSet D)
    (hq : ∀ x, 0 ≤ q x) (hL : ∀ x ∈ D, L ≤ ell x)
    (hqInt : IntegrableOn q D m)
    (hfInt : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) D m) :
    Real.exp (beta * L) * (∫ x in D, q x ∂m) ≤ temperedMass m ell q beta D := by
  calc
    Real.exp (beta * L) * (∫ x in D, q x ∂m) =
        ∫ x in D, Real.exp (beta * L) * q x ∂m := (integral_const_mul _ _).symm
    _ ≤ temperedMass m ell q beta D := by
      apply setIntegral_mono_on (hqInt.const_mul _) hfInt hD
      intro x hx
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hL x hx) hbeta)) (hq x)

theorem tempered_mass_mono (m : Measure X) (ell q : X → ℝ)
    (beta : ℝ) {D A : Set X} (hsub : D ⊆ A) (hq : ∀ x, 0 ≤ q x)
    (hfInt : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) A m) :
    temperedMass m ell q beta D ≤ temperedMass m ell q beta A := by
  apply setIntegral_mono_set hfInt
  · exact Filter.Eventually.of_forall (fun x =>
      mul_nonneg (Real.exp_pos _).le (hq x))
  · exact Filter.Eventually.of_forall (fun x hx => hsub hx)

theorem integrated_tempering_gap (m : Measure X) (ell q : X → ℝ)
    {beta L U : ℝ} {D A C : Set X}
    (hbeta : 0 ≤ beta) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (hsub : D ⊆ A) (hq : ∀ x, 0 ≤ q x)
    (hL : ∀ x ∈ D, L ≤ ell x) (hU : ∀ x ∈ C, ell x ≤ U)
    (hqD : IntegrableOn q D m) (hqC : IntegrableOn q C m)
    (hfA : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) A m)
    (hfC : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) C m)
    (hp : 0 < ∫ x in D, q x ∂m) :
    temperedMass m ell q beta C ≤
      (((∫ x in C, q x ∂m) / (∫ x in D, q x ∂m)) *
        Real.exp (beta * (U - L))) * temperedMass m ell q beta A := by
  let M := ∫ x in C, q x ∂m
  let d := ∫ x in D, q x ∂m
  let r := (M / d) * Real.exp (beta * (U - L))
  have hM : 0 ≤ M := integral_nonneg hq
  have hd : 0 < d := hp
  have hr : 0 ≤ r := mul_nonneg (div_nonneg hM hd.le) (Real.exp_pos _).le
  have hlow : Real.exp (beta * L) * d ≤ temperedMass m ell q beta A :=
    (tempered_mass_lower m ell q hbeta hD hq hL hqD (hfA.mono_set hsub)).trans
      (tempered_mass_mono m ell q beta hsub hq hfA)
  have hexp : Real.exp (beta * (U - L)) * Real.exp (beta * L) =
      Real.exp (beta * U) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hid : Real.exp (beta * U) * M = r * (Real.exp (beta * L) * d) := by
    dsimp [r]
    rw [← hexp]
    field_simp [ne_of_gt hd]
  calc
    temperedMass m ell q beta C ≤ Real.exp (beta * U) * M :=
      tempered_mass_upper m ell q hbeta hC hq hU hqC hfC
    _ = r * (Real.exp (beta * L) * d) := hid
    _ ≤ r * temperedMass m ell q beta A := mul_le_mul_of_nonneg_left hlow hr

theorem normalization_preserves_gap {a c r Z : ℝ} (hZ : 0 < Z) (h : c ≤ r * a) :
    c / Z ≤ r * (a / Z) := by
  calc
    c / Z ≤ (r * a) / Z := div_le_div_of_nonneg_right h hZ.le
    _ = r * (a / Z) := by ring

variable {I : Type*} [Fintype I]

theorem sum_temperature_bound {beta : I → ℝ} {b gap K : ℝ}
    (hb : ∀ i, b ≤ beta i) (hgap : 0 ≤ gap) (hK : 0 ≤ K) :
    (∑ i, K * Real.exp (-(beta i) * gap)) ≤
      (Fintype.card I : ℝ) * K * Real.exp (-b * gap) := by
  calc
    (∑ i, K * Real.exp (-(beta i) * gap)) ≤
        ∑ _i : I, K * Real.exp (-b * gap) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.exp_le_exp.mpr
      nlinarith [hb i]
    _ = (Fintype.card I : ℝ) * K * Real.exp (-b * gap) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

variable {W : Type*} [MeasurableSpace W] [DecidableEq I]

theorem coupled_cold_bias_exponential (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (Y : ℕ → W → I → X) (A C : Set X) (R : X → X → Prop) (beta : I → ℝ)
    {b gap K : ℝ} (hb : ∀ i, b ≤ beta i) (hgap : 0 ≤ gap) (hK : 0 ≤ K)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n))
    (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep R (Y n ω) (Y (n + 1) ω))
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    (hr : ∀ i, (ν i).real C ≤
      (K * Real.exp (-(beta i) * gap)) * (ν i).real A)
    (hp : 0 < ∏ i, (ν i).real A)
    (cold : I) (hcold : (ν cold).real A ≤ 1 / 2) (n : ℕ) :
    1 / 2 - (n : ℝ) * (Fintype.card I : ℝ) * K * Real.exp (-b * gap) ≤
      conditionalEvent μ (atTime Y (allIn A) 0)
        (atTime Y {x | x cold ∈ A} n) - (ν cold).real A := by
  have hmain := coupled_cold_bias μ ν Y A C R
    (fun i => K * Real.exp (-(beta i) * gap))
    hA hC hY hlaw hmove hR hr hp cold hcold n
  have hsum := sum_temperature_bound hb hgap hK
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (n : ℝ) by positivity)
  nlinarith

theorem temperature_resource_bound {d t c x : ℝ}
    (hlow : 1 / 2 - t * c * Real.exp (-x) ≤ d) (hclose : d ≤ 1 / 4) :
    x ≤ Real.log (4 * t * c) := by
  have h : (1 / 4 : ℝ) ≤ t * c * Real.exp (-x) := by linarith
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  have hfinal : Real.exp x ≤ 4 * t * c := by
    simp only [mul_assoc, he, mul_one] at hmul
    nlinarith
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos x) hfinal)).mpr hfinal

end HotReplica
