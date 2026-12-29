module

public import SpectralRecovery.Switch

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open MeasureTheory Filter Topology Sequence

theorem below_approximation (q : ℝ) :
    ∃ P : ℕ → Polynomial ℝ, (∀ n z, z ∈ Set.Icc (0:ℝ) 1 → ‖(P n).eval z‖ ≤ 2) ∧
      ∀ z ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n => (P n).eval z) atTop (𝓝 (below q z)) := by
  let g := fun (n : ℕ) (z : ℝ) => min 1 (max 0 ((n:ℝ)*(q-z)))
  have h (n : ℕ) : Continuous (g n) := by unfold g; fun_prop
  choose P hp using fun n : ℕ =>
    exists_polynomial_near_of_continuousOn 0 1 _ (h n).continuousOn
      (1/((n:ℝ)+1)) (by positivity)
  refine ⟨P,?_,?_⟩
  · intro n z hz
    have h₁ : 0 ≤ g n z := le_min zero_le_one (le_max_left _ _)
    have h₂ : g n z ≤ 1 := min_le_left _ _
    have h₃ : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have h₄ := abs_lt.mp (hp n z hz)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  intro z hz
  have he : ∀ᶠ n : ℕ in atTop, g n z = below q z := by
    by_cases hlt : z < q
    · obtain ⟨N,hN⟩ := exists_nat_gt (1 / (q-z))
      filter_upwards [eventually_ge_atTop N] with n hn
      have h' := (div_lt_iff₀ (sub_pos.mpr hlt)).mp
        (hN.trans_le (Nat.cast_le.mpr hn))
      simp [g, below, hlt, min_eq_left (h'.le.trans (le_max_right _ _))]
    filter_upwards with n
    have h' : (n:ℝ)*(q-z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (sub_nonpos.mpr (le_of_not_gt hlt))
    simp [g, below,hlt,h']
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs,←hn]
  exact (hp n z hz).le

variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]

theorem weighted_poly_integrable {μ : Measure Ω} (X : Contrast Ω)
    {f : Ω → ℝ} (hf : Integrable f μ) (p : Polynomial ℝ) :
    Integrable (fun w => p.eval (X.z w) * f w) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) p.continuous.continuousOn
  exact hf.bdd_mul (p.continuous.measurable.comp X.measurable).aestronglyMeasurable
    (ae_of_all _ (fun w => hC _ (X.bound w)))

theorem weighted_poly_limit {μ : Measure Ω} (X : Contrast Ω)
    {f : Ω → ℝ} (hf : Integrable f μ) (q : ℝ) (P : ℕ → Polynomial ℝ)
    (hb : ∀ n z, z ∈ Set.Icc (0:ℝ) 1 → ‖(P n).eval z‖ ≤ 2)
    (ht : ∀ z ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n => (P n).eval z) atTop (𝓝 (below q z))) :
    Tendsto (fun n => ∫ w, (P n).eval (X.z w) * f w ∂μ) atTop
      (𝓝 (∫ w, below q (X.z w) * f w ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => 2*‖f w‖)
    (fun n => (weighted_poly_integrable X hf (P n)).aestronglyMeasurable)
    (hf.norm.const_mul 2) ?_ ?_
  · intro n
    filter_upwards with w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n _ (X.bound w)) (norm_nonneg _)
  filter_upwards with w
  exact (ht _ (X.bound w)).mul_const _

theorem weighted_below {μ : Measure Ω} {ν : Measure Ψ} (X : Contrast Ω) (U : Contrast Ψ)
    {f : Ω → ℝ} {g : Ψ → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (q : ℝ) (hm : ∀ n : ℕ, (∫ w, X.z w^n * f w ∂μ) = ∫ w, U.z w^n * g w ∂ν) :
    (∫ w, below q (X.z w) * f w ∂μ) = ∫ w, below q (U.z w) * g w ∂ν := by
  have he (p : Polynomial ℝ) : (∫ w, p.eval (X.z w) * f w ∂μ) =
      ∫ w, p.eval (U.z w) * g w ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p r h₁ h₂ =>
        simp only [Polynomial.eval_add,add_mul]
        rw [integral_add (weighted_poly_integrable X hf p) (weighted_poly_integrable X hf r),
          integral_add (weighted_poly_integrable U hg p) (weighted_poly_integrable U hg r),h₁,h₂]
    | monomial n a =>
        simp only [Polynomial.eval_monomial, mul_assoc, integral_const_mul, hm]
  obtain ⟨P,hb,ht⟩ := below_approximation q
  have hlim := weighted_poly_limit X hf q P hb ht
  simp_rw [he] at hlim
  exact tendsto_nhds_unique hlim (weighted_poly_limit U hg q P hb ht)

theorem integrable_contrast_power {μ : Measure Ω} (X : Contrast Ω)
    {f : Ω → ℝ} (hf : Integrable f μ) (k : ℕ) :
    Integrable (fun w => X.z w^k * f w) μ := by
  apply hf.bdd_mul (c := 1) (X.measurable.pow_const k).aestronglyMeasurable
  filter_upwards with w
  have h := X.bound w
  rw [Real.norm_of_nonneg (pow_nonneg h.1 _)]
  exact pow_le_one₀ h.1 h.2

theorem integrable_below {μ : Measure Ω} (X : Contrast Ω)
    {f : Ω → ℝ} (hf : Integrable f μ) (q : ℝ) :
    Integrable (fun w => below q (X.z w) * f w) μ := by
  have hm : Measurable (fun w => below q (X.z w)) :=
    Measurable.ite (measurableSet_lt X.measurable measurable_const)
      measurable_const measurable_const
  apply hf.bdd_mul (c := 1) hm.aestronglyMeasurable
  filter_upwards with w
  unfold below
  split <;> simp

theorem contrast_powers {μ : Measure Ω} [IsFiniteMeasure μ] (X : Contrast Ω) (k : ℕ) :
    Integrable (fun w => X.z w^k) μ := by
  simpa using integrable_contrast_power X (integrable_const (μ := μ) (1:ℝ)) k

theorem below_product {μ : Measure Ω} [IsFiniteMeasure μ] (S T : Contrast Ω) (q : ℝ) :
    Integrable (fun w => below q (S.z w) * below q (T.z w)) μ := by
  simpa using integrable_below S (integrable_below T (integrable_const (μ := μ) (1:ℝ)) q) q

/-- `lem:triplecontrast` Scores on disjoint site groups determine the
probability that all pair contrasts are below one threshold. -/
theorem triple_contrast
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y Z : Contrast Ω) (U V W : Contrast Ψ) (q : ℝ)
    (hm : ∀ a b c, scoreTest μ X Y Z a b c = scoreTest ν U V W a b c) :
    tailTest μ X Y Z q = tailTest ν U V W q := by
  have hx (b c : ℕ) :
      (∫ w, below q (X.z w) * (Y.z w^b * Z.z w^c) ∂μ) =
      ∫ w, below q (U.z w) * (V.z w^b * W.z w^c) ∂ν := by
    apply weighted_below X U (integrable_contrast_power Y (contrast_powers Z c) b)
      (integrable_contrast_power V (contrast_powers W c) b)
    intro a
    simpa only [scoreTest,linked_score_moment,mul_assoc] using hm a b c
  have hy (c : ℕ) :
      (∫ w, below q (Y.z w) * (below q (X.z w) * Z.z w^c) ∂μ) =
      ∫ w, below q (V.z w) * (below q (U.z w) * W.z w^c) ∂ν := by
    apply weighted_below Y V (integrable_below X (contrast_powers Z c) q)
      (integrable_below U (contrast_powers W c) q)
    intro b
    simpa only [mul_left_comm (below q _) (_^_)] using hx b c
  have h : (∫ w, below q (Z.z w) * (below q (Y.z w) * below q (X.z w)) ∂μ) =
      ∫ w, below q (W.z w) * (below q (V.z w) * below q (U.z w)) ∂ν := by
    apply weighted_below Z W (below_product Y X q) (below_product V U q)
    intro c
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hy c
  simpa only [tailTest,mul_assoc,mul_comm,mul_left_comm] using h

/-- `cor:linkedtriple` Distinct survival probabilities at the switch time
force distinct finite linked-block score laws. -/
theorem linked_triple
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y Z : Contrast Ω) (U V W : Contrast Ψ) (q r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hg : tailTest μ X Y Z q = Switch.survival false r)
    (hh : tailTest ν U V W q = Switch.survival true r) :
    ∃ a b c, scoreTest μ X Y Z a b c ≠ scoreTest ν U V W a b c := by
  by_contra! h
  have hz := triple_contrast μ ν X Y Z U V W q h
  rw [hg,hh] at hz
  exact (Switch.triple_distinguishable r hr hr').ne' hz

end
end SpectralRecovery
