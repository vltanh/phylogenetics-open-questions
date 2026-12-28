module

public import PointwiseML.JukesCantor

@[expose] public section

namespace PointwiseML

noncomputable section

/-- Lemma 3.1(a): an exact density ratio on the common late-genealogy event. -/
theorem late_density_ratio (rate η T Δ t₁ t₂ t₃ : ℝ) :
    lateDensity rate η (T + Δ) t₁ t₂ t₃ =
      Real.exp (6 * rate * Δ) * lateDensity rate η T t₁ t₂ t₃ := by
  unfold lateDensity
  rw [mul_left_comm (Real.exp _) (rate ^ 3), ← Real.exp_add]
  congr 1
  congr 1
  ring

theorem late_density_strict {rate η T Δ t₁ t₂ t₃ : ℝ}
    (hrate : 0 < rate) (hΔ : 0 < Δ) :
    lateDensity rate η T t₁ t₂ t₃ < lateDensity rate η (T + Δ) t₁ t₂ t₃ := by
  rw [late_density_ratio]
  have hd : 0 < lateDensity rate η T t₁ t₂ t₃ := by
    unfold lateDensity; positivity
  have he : 1 < Real.exp (6 * rate * Δ) := Real.one_lt_exp_iff.mpr (by positivity)
  nlinarith

/-- Lemma 3.1(b): every compatible history favors the older hypothesis. -/
theorem compatible_hazard_gap_positive {rate η Δ x y : ℝ}
    (hrate : 0 < rate) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mergers : Fin 3) : 0 < hazardGap rate η Δ mergers x y := by
  have hΔpos : 0 < Δ := lt_of_lt_of_le hη hΔ
  fin_cases mergers
  · norm_num [hazardGap]
    positivity
  · norm_num [hazardGap]
    apply mul_pos hrate
    linarith
  · norm_num [hazardGap]
    apply mul_pos hrate
    linarith

theorem hazard_gap_identity (rate η Δ x y : ℝ) (mergers : Fin 3) :
    youngerExposure rate η Δ mergers x y - olderExposure rate η mergers x y =
      hazardGap rate η Δ mergers x y := by
  fin_cases mergers <;>
    norm_num [youngerExposure, olderExposure, hazardGap] <;> ring

/-- Exact compatible-history ratio, after canceling the identical post-root
factor and the three pair-merger rate factors collected into `c`. -/
theorem compatible_density_ratio (rate η Δ x y c : ℝ) (mergers : Fin 3) :
    c * Real.exp (-olderExposure rate η mergers x y) =
      Real.exp (hazardGap rate η Δ mergers x y) *
        (c * Real.exp (-youngerExposure rate η Δ mergers x y)) := by
  rw [mul_left_comm (Real.exp _) c, ← Real.exp_add]
  congr 1
  congr 1
  linarith [hazard_gap_identity rate η Δ x y mergers]

theorem compatible_density_strict {rate η Δ x y f : ℝ}
    (hrate : 0 < rate) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 < f) (mergers : Fin 3) :
    f < Real.exp (hazardGap rate η Δ mergers x y) * f := by
  have he : 1 < Real.exp (hazardGap rate η Δ mergers x y) :=
    Real.one_lt_exp_iff.mpr (compatible_hazard_gap_positive hrate hη hΔ hx hy mergers)
  nlinarith

lemma derivative_exp_linear (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa only [id_eq, mul_one, one_mul, mul_comm c] using ((hasDerivAt_id t).const_mul c).exp

/-- Lemma 3.2: the three explicit functions solve the killed-chain forward
equations with transition rates twice the pair rate and the pair rate. -/
theorem killed_chain_initial (rate : ℝ) :
    killed₀ rate 0 = 1 ∧ killed₁ rate 0 = 0 ∧ killed₂ rate 0 = 0 := by
  norm_num [killed₀, killed₁, killed₂]

theorem killed_chain_derivatives (rate t : ℝ) :
    HasDerivAt (killed₀ rate) (-6 * rate * killed₀ rate t) t ∧
    HasDerivAt (killed₁ rate) (2 * rate * killed₀ rate t - 3 * rate * killed₁ rate t) t ∧
    HasDerivAt (killed₂ rate) (rate * killed₁ rate t - rate * killed₂ rate t) t := by
  have h₆ := derivative_exp_linear (-6 * rate) t
  have h₃ := derivative_exp_linear (-3 * rate) t
  have h₁ := derivative_exp_linear (-rate) t
  refine ⟨?_, ?_, ?_⟩
  · exact h₆
  · convert (h₃.sub h₆).const_mul (2 / 3 : ℝ) using 1
    · rfl
    · simp only [killed₀, killed₁]
      ring
  · convert ((h₁.const_mul (1 / 5 : ℝ)).sub (h₃.const_mul (1 / 3 : ℝ))).add
      (h₆.const_mul (2 / 15 : ℝ)) using 1
    · rfl
    · simp only [killed₁, killed₂]
      ring

lemma linear_ode_unique (c : ℝ) (forcing f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (c * f t + forcing t) t)
    (hg : ∀ t, HasDerivAt g (c * g t + forcing t) t)
    (hinit : f 0 = g 0) : f = g := by
  let D : ℝ → ℝ := fun t => Real.exp (-c * t) * (f t - g t)
  have hD (t : ℝ) : HasDerivAt D 0 t := by
    convert (derivative_exp_linear (-c) t).mul ((hf t).sub (hg t)) using 1
    simp only [Pi.sub_apply]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).deriv)
  funext t
  have hz : D t = 0 := by simpa [D, hinit] using hc t 0
  change Real.exp (-c * t) * (f t - g t) = 0 at hz
  have hne := ne_of_gt (Real.exp_pos (-c * t))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)

/-- The ODE certificate uniquely identifies the explicit killed-chain solution. -/
theorem killed_chain_unique (rate : ℝ) (p₀ p₁ p₂ : ℝ → ℝ)
    (hinit : p₀ 0 = 1 ∧ p₁ 0 = 0 ∧ p₂ 0 = 0)
    (h₀ : ∀ t, HasDerivAt p₀ (-6 * rate * p₀ t) t)
    (h₁ : ∀ t, HasDerivAt p₁ (2 * rate * p₀ t - 3 * rate * p₁ t) t)
    (h₂ : ∀ t, HasDerivAt p₂ (rate * p₁ t - rate * p₂ t) t) :
    p₀ = killed₀ rate ∧ p₁ = killed₁ rate ∧ p₂ = killed₂ rate := by
  have he₀ : p₀ = killed₀ rate := by
    apply linear_ode_unique (-6 * rate) (fun _ => 0)
    · intro t; simpa using h₀ t
    · intro t; simpa using (killed_chain_derivatives rate t).1
    · simpa [killed₀] using hinit.1
  have he₁ : p₁ = killed₁ rate := by
    apply linear_ode_unique (-3 * rate) (fun t => 2 * rate * killed₀ rate t)
    · intro t
      simpa [he₀, sub_eq_add_neg, neg_mul, add_comm] using h₁ t
    · intro t
      simpa [sub_eq_add_neg, neg_mul, add_comm] using (killed_chain_derivatives rate t).2.1
    · simpa [killed₁] using hinit.2.1
  have he₂ : p₂ = killed₂ rate := by
    apply linear_ode_unique (-rate) (fun t => rate * killed₁ rate t)
    · intro t
      simpa [he₁, sub_eq_add_neg, neg_mul, add_comm] using h₂ t
    · intro t
      simpa [sub_eq_add_neg, neg_mul, add_comm] using (killed_chain_derivatives rate t).2.2
    · exact hinit.2.2.trans ((killed_chain_initial rate).2.2.symm)
  exact ⟨he₀, he₁, he₂⟩

theorem cherry_survival_expansion (rate t : ℝ) :
    cherrySurvival rate t =
      (1 / 5 : ℝ) * Real.exp (-rate * t) +
      (1 / 3 : ℝ) * Real.exp (-3 * rate * t) +
      (7 / 15 : ℝ) * Real.exp (-6 * rate * t) := by
  unfold cherrySurvival killed₀ killed₁ killed₂
  ring

theorem cherry_survival_lower {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 ≤ t) :
    Real.exp (-6 * rate * t) ≤ cherrySurvival rate t := by
  have hprod : 0 ≤ rate * t := mul_nonneg hrate ht
  have h₁ : Real.exp (-6 * rate * t) ≤ Real.exp (-rate * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h₃ : Real.exp (-6 * rate * t) ≤ Real.exp (-3 * rate * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [cherry_survival_expansion]
  linarith

/-- Theorem 3.3: the exact one-locus support mass, in closed form. -/
theorem compatibility_mass_expansion (rate η Δ : ℝ) :
    compatibilityMass rate η Δ =
      (1 / 5 : ℝ) * Real.exp (3 * rate * η - 6 * rate * Δ) +
      (1 / 3 : ℝ) * Real.exp (rate * η - 6 * rate * Δ) +
      (7 / 15 : ℝ) * Real.exp (-2 * rate * η - 6 * rate * Δ) := by
  unfold compatibilityMass
  rw [cherry_survival_expansion]
  have he₁ : Real.exp (4 * rate * η - 6 * rate * Δ) * Real.exp (-rate * η) =
      Real.exp (3 * rate * η - 6 * rate * Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he₃ : Real.exp (4 * rate * η - 6 * rate * Δ) * Real.exp (-3 * rate * η) =
      Real.exp (rate * η - 6 * rate * Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he₆ : Real.exp (4 * rate * η - 6 * rate * Δ) * Real.exp (-6 * rate * η) =
      Real.exp (-2 * rate * η - 6 * rate * Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (1 / 5 : ℝ) * (Real.exp (4 * rate * η - 6 * rate * Δ) * Real.exp (-rate * η)) +
        (1 / 3 : ℝ) * (Real.exp (4 * rate * η - 6 * rate * Δ) * Real.exp (-3 * rate * η)) +
        (7 / 15 : ℝ) * (Real.exp (4 * rate * η - 6 * rate * Δ) * Real.exp (-6 * rate * η)) := by ring
    _ = _ := by rw [he₁, he₃, he₆]

theorem compatibility_mass_positive (rate η Δ : ℝ) : 0 < compatibilityMass rate η Δ := by
  rw [compatibility_mass_expansion]
  positivity

theorem compatibility_mass_le_one {rate η Δ : ℝ}
    (hrate : 0 ≤ rate) (hη : 0 ≤ η) (hΔ : η ≤ Δ) :
    compatibilityMass rate η Δ ≤ 1 := by
  have hprod : rate * η ≤ rate * Δ := mul_le_mul_of_nonneg_left hΔ hrate
  have hηprod : 0 ≤ rate * η := mul_nonneg hrate hη
  have h₁ : Real.exp (3 * rate * η - 6 * rate * Δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h₃ : Real.exp (rate * η - 6 * rate * Δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h₆ : Real.exp (-2 * rate * η - 6 * rate * Δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [compatibility_mass_expansion]
  linarith

theorem gene_risk_late_lower {rate η Δ : ℝ} (m : ℕ)
    (hrate : 0 ≤ rate) (hη : 0 ≤ η) : lateMass rate η Δ m ≤ geneRisk rate η Δ m := by
  have hbase : Real.exp (-(2 * rate * η + 6 * rate * Δ)) ≤ compatibilityMass rate η Δ := by
    unfold compatibilityMass
    calc
      _ = Real.exp (4 * rate * η - 6 * rate * Δ) * Real.exp (-6 * rate * η) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cherry_survival_lower hrate hη)
        (Real.exp_pos _).le
  have hp := pow_le_pow_left₀ (Real.exp_pos (-(2 * rate * η + 6 * rate * Δ))).le hbase m
  have he : lateMass rate η Δ m = Real.exp (-(2 * rate * η + 6 * rate * Δ)) ^ m := by
    unfold lateMass
    rw [show -(m : ℝ) * (2 * rate * η + 6 * rate * Δ) =
      (m : ℝ) * (-(2 * rate * η + 6 * rate * Δ)) by ring, Real.exp_natCast_mul]
  rw [he]
  exact hp

/-- The Kingman mean lengths from 2,3,4 lineages are bounded by the 4-lineage mean. -/
theorem post_root_length_exact {rate : ℝ} (hrate : rate ≠ 0) :
    postRootLengthBound rate = 11 / (3 * rate) := by
  unfold postRootLengthBound
  field_simp [hrate]
  ring

theorem smaller_post_root_bounds {rate : ℝ} (hrate : 0 < rate) :
    0 ≤ postRootLengthBound rate ∧ 2 / rate ≤ postRootLengthBound rate ∧
      3 / rate ≤ postRootLengthBound rate := by
  rw [post_root_length_exact (ne_of_gt hrate)]
  constructor
  · positivity
  constructor <;> apply (div_le_div_iff₀ hrate (by positivity : 0 < 3 * rate)).2 <;> nlinarith

/-- The standard exponential waiting-time survival, explicitly connected to
Mathlib's exponential probability measure. -/
theorem exponential_tail {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure r).real (Set.Ioi t) = Real.exp (-r * t) := by
  let := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [← Set.compl_Iic, MeasureTheory.measureReal_compl measurableSet_Iic,
    MeasureTheory.probReal_univ, ← ProbabilityTheory.cdf_eq_real,
    ProbabilityTheory.cdf_expMeasure_eq hr]
  simp [ht]

theorem late_survival_product {rate η Δ : ℝ}
    (hrate : 0 < rate) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) :
    ((ProbabilityTheory.expMeasure rate).real (Set.Ioi η)) ^ 2 *
      (ProbabilityTheory.expMeasure (6 * rate)).real (Set.Ioi Δ) = lateMass rate η Δ 1 := by
  rw [exponential_tail hrate hη, exponential_tail (by positivity : 0 < 6 * rate) hΔ]
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  unfold lateMass
  congr 1
  norm_num
  ring

end
end PointwiseML
