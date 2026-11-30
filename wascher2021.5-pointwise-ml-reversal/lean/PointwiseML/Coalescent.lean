import PointwiseML.JukesCantor

namespace PointwiseML

noncomputable section

/-- Lemma 3.1(a): an exact density ratio on the common late-genealogy event. -/
theorem late_density_ratio (λ η T Δ t₁ t₂ t₃ : ℝ) :
    lateDensity λ η (T + Δ) t₁ t₂ t₃ =
      Real.exp (6 * λ * Δ) * lateDensity λ η T t₁ t₂ t₃ := by
  unfold lateDensity
  rw [mul_left_comm (Real.exp _) (λ ^ 3), ← Real.exp_add]
  congr 1
  congr 1
  ring

theorem late_density_strict {λ η T Δ t₁ t₂ t₃ : ℝ}
    (hλ : 0 < λ) (hΔ : 0 < Δ) :
    lateDensity λ η T t₁ t₂ t₃ < lateDensity λ η (T + Δ) t₁ t₂ t₃ := by
  rw [late_density_ratio]
  have hd : 0 < lateDensity λ η T t₁ t₂ t₃ := by
    unfold lateDensity; positivity
  have he : 1 < Real.exp (6 * λ * Δ) := Real.one_lt_exp_iff.mpr (by positivity)
  nlinarith

/-- Lemma 3.1(b): every compatible history favors the older hypothesis. -/
theorem compatible_hazard_gap_positive {λ η Δ x y : ℝ}
    (hλ : 0 < λ) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mergers : Fin 3) : 0 < hazardGap λ η Δ mergers x y := by
  have hΔpos : 0 < Δ := lt_of_lt_of_le hη hΔ
  fin_cases mergers
  · simp only [hazardGap, if_pos rfl]
    positivity
  · norm_num [hazardGap]
    apply mul_pos hλ
    linarith
  · norm_num [hazardGap]
    apply mul_pos hλ
    linarith

theorem hazard_gap_identity (λ η Δ x y : ℝ) (mergers : Fin 3) :
    youngerExposure λ η Δ mergers x y - olderExposure λ η mergers x y =
      hazardGap λ η Δ mergers x y := by
  fin_cases mergers <;>
    norm_num [youngerExposure, olderExposure, hazardGap] <;> ring

/-- Exact compatible-history ratio, after canceling the identical post-root
factor and the three pair-merger rate factors collected into `c`. -/
theorem compatible_density_ratio (λ η Δ x y c : ℝ) (mergers : Fin 3) :
    c * Real.exp (-olderExposure λ η mergers x y) =
      Real.exp (hazardGap λ η Δ mergers x y) *
        (c * Real.exp (-youngerExposure λ η Δ mergers x y)) := by
  rw [mul_left_comm (Real.exp _) c, ← Real.exp_add]
  congr 1
  congr 1
  linarith [hazard_gap_identity λ η Δ x y mergers]

theorem compatible_density_strict {λ η Δ x y f : ℝ}
    (hλ : 0 < λ) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 < f) (mergers : Fin 3) :
    f < Real.exp (hazardGap λ η Δ mergers x y) * f := by
  have he : 1 < Real.exp (hazardGap λ η Δ mergers x y) :=
    Real.one_lt_exp_iff.mpr (compatible_hazard_gap_positive hλ hη hΔ hx hy mergers)
  nlinarith

lemma derivative_exp_linear (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  convert ((hasDerivAt_id t).const_mul c).exp using 1 <;> ring

/-- Lemma 3.2: the three explicit functions solve the killed-chain forward
equations with rates 2λ and λ and killing-inclusive diagonals −6λ,−3λ,−λ. -/
theorem killed_chain_initial (λ : ℝ) :
    killed₀ λ 0 = 1 ∧ killed₁ λ 0 = 0 ∧ killed₂ λ 0 = 0 := by
  norm_num [killed₀, killed₁, killed₂]

theorem killed_chain_derivatives (λ t : ℝ) :
    HasDerivAt (killed₀ λ) (-6 * λ * killed₀ λ t) t ∧
    HasDerivAt (killed₁ λ) (2 * λ * killed₀ λ t - 3 * λ * killed₁ λ t) t ∧
    HasDerivAt (killed₂ λ) (λ * killed₁ λ t - λ * killed₂ λ t) t := by
  have h₆ := derivative_exp_linear (-6 * λ) t
  have h₃ := derivative_exp_linear (-3 * λ) t
  have h₁ := derivative_exp_linear (-λ) t
  refine ⟨?_, ?_, ?_⟩
  · simpa only [killed₀] using h₆
  · convert (h₃.sub h₆).const_mul (2 / 3 : ℝ) using 1 <;>
      simp only [killed₀, killed₁] <;> ring
  · convert ((h₁.const_mul (1 / 5 : ℝ)).sub (h₃.const_mul (1 / 3 : ℝ))).add
      (h₆.const_mul (2 / 15 : ℝ)) using 1 <;>
      simp only [killed₁, killed₂] <;> ring

lemma linear_ode_unique (c : ℝ) (forcing f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (c * f t + forcing t) t)
    (hg : ∀ t, HasDerivAt g (c * g t + forcing t) t)
    (hinit : f 0 = g 0) : f = g := by
  let D : ℝ → ℝ := fun t => Real.exp (-c * t) * (f t - g t)
  have hD (t : ℝ) : HasDerivAt D 0 t := by
    convert (derivative_exp_linear (-c) t).mul ((hf t).sub (hg t)) using 1 <;> ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).deriv)
  funext t
  have hz : D t = 0 := by simpa [D, hinit] using hc t 0
  change Real.exp (-c * t) * (f t - g t) = 0 at hz
  have hne := ne_of_gt (Real.exp_pos (-c * t))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)

/-- The ODE certificate uniquely identifies the explicit killed-chain solution. -/
theorem killed_chain_unique (λ : ℝ) (p₀ p₁ p₂ : ℝ → ℝ)
    (hinit : p₀ 0 = 1 ∧ p₁ 0 = 0 ∧ p₂ 0 = 0)
    (h₀ : ∀ t, HasDerivAt p₀ (-6 * λ * p₀ t) t)
    (h₁ : ∀ t, HasDerivAt p₁ (2 * λ * p₀ t - 3 * λ * p₁ t) t)
    (h₂ : ∀ t, HasDerivAt p₂ (λ * p₁ t - λ * p₂ t) t) :
    p₀ = killed₀ λ ∧ p₁ = killed₁ λ ∧ p₂ = killed₂ λ := by
  have he₀ : p₀ = killed₀ λ := by
    apply linear_ode_unique (-6 * λ) (fun _ => 0)
    · intro t; simpa using h₀ t
    · intro t; simpa using (killed_chain_derivatives λ t).1
    · simpa [killed₀] using hinit.1
  have he₁ : p₁ = killed₁ λ := by
    apply linear_ode_unique (-3 * λ) (fun t => 2 * λ * killed₀ λ t)
    · intro t; convert h₁ t using 1 <;> simp only [he₀] <;> ring
    · intro t; convert (killed_chain_derivatives λ t).2.1 using 1 <;> ring
    · simpa [killed₁] using hinit.2.1
  have he₂ : p₂ = killed₂ λ := by
    apply linear_ode_unique (-λ) (fun t => λ * killed₁ λ t)
    · intro t; convert h₂ t using 1 <;> simp only [he₁] <;> ring
    · intro t; convert (killed_chain_derivatives λ t).2.2 using 1 <;> ring
    · exact hinit.2.2.trans ((killed_chain_initial λ).2.2.symm)
  exact ⟨he₀, he₁, he₂⟩

theorem cherry_survival_expansion (λ t : ℝ) :
    cherrySurvival λ t =
      (1 / 5 : ℝ) * Real.exp (-λ * t) +
      (1 / 3 : ℝ) * Real.exp (-3 * λ * t) +
      (7 / 15 : ℝ) * Real.exp (-6 * λ * t) := by
  unfold cherrySurvival killed₀ killed₁ killed₂
  ring

theorem cherry_survival_lower {λ t : ℝ} (hλ : 0 ≤ λ) (ht : 0 ≤ t) :
    Real.exp (-6 * λ * t) ≤ cherrySurvival λ t := by
  have hprod : 0 ≤ λ * t := mul_nonneg hλ ht
  have h₁ : Real.exp (-6 * λ * t) ≤ Real.exp (-λ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h₃ : Real.exp (-6 * λ * t) ≤ Real.exp (-3 * λ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [cherry_survival_expansion]
  linarith

/-- Theorem 3.3: the exact one-locus support mass, in closed form. -/
theorem compatibility_mass_expansion (λ η Δ : ℝ) :
    compatibilityMass λ η Δ =
      (1 / 5 : ℝ) * Real.exp (3 * λ * η - 6 * λ * Δ) +
      (1 / 3 : ℝ) * Real.exp (λ * η - 6 * λ * Δ) +
      (7 / 15 : ℝ) * Real.exp (-2 * λ * η - 6 * λ * Δ) := by
  unfold compatibilityMass
  rw [cherry_survival_expansion]
  have he₁ : Real.exp (4 * λ * η - 6 * λ * Δ) * Real.exp (-λ * η) =
      Real.exp (3 * λ * η - 6 * λ * Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he₃ : Real.exp (4 * λ * η - 6 * λ * Δ) * Real.exp (-3 * λ * η) =
      Real.exp (λ * η - 6 * λ * Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he₆ : Real.exp (4 * λ * η - 6 * λ * Δ) * Real.exp (-6 * λ * η) =
      Real.exp (-2 * λ * η - 6 * λ * Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (1 / 5 : ℝ) * (Real.exp (4 * λ * η - 6 * λ * Δ) * Real.exp (-λ * η)) +
        (1 / 3 : ℝ) * (Real.exp (4 * λ * η - 6 * λ * Δ) * Real.exp (-3 * λ * η)) +
        (7 / 15 : ℝ) * (Real.exp (4 * λ * η - 6 * λ * Δ) * Real.exp (-6 * λ * η)) := by ring
    _ = _ := by rw [he₁, he₃, he₆]

theorem compatibility_mass_positive (λ η Δ : ℝ) : 0 < compatibilityMass λ η Δ := by
  rw [compatibility_mass_expansion]
  positivity

theorem compatibility_mass_le_one {λ η Δ : ℝ}
    (hλ : 0 ≤ λ) (hη : 0 ≤ η) (hΔ : η ≤ Δ) :
    compatibilityMass λ η Δ ≤ 1 := by
  have hprod : λ * η ≤ λ * Δ := mul_le_mul_of_nonneg_left hΔ hλ
  have hηprod : 0 ≤ λ * η := mul_nonneg hλ hη
  have h₁ : Real.exp (3 * λ * η - 6 * λ * Δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h₃ : Real.exp (λ * η - 6 * λ * Δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h₆ : Real.exp (-2 * λ * η - 6 * λ * Δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [compatibility_mass_expansion]
  linarith

theorem gene_risk_late_lower {λ η Δ : ℝ} (m : ℕ)
    (hλ : 0 ≤ λ) (hη : 0 ≤ η) : lateMass λ η Δ m ≤ geneRisk λ η Δ m := by
  have hbase : Real.exp (-(2 * λ * η + 6 * λ * Δ)) ≤ compatibilityMass λ η Δ := by
    unfold compatibilityMass
    calc
      _ = Real.exp (4 * λ * η - 6 * λ * Δ) * Real.exp (-6 * λ * η) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cherry_survival_lower hλ hη)
        (Real.exp_pos _).le
  have hp := pow_le_pow_left₀ (Real.exp_pos (-(2 * λ * η + 6 * λ * Δ))).le hbase m
  have he : lateMass λ η Δ m = Real.exp (-(2 * λ * η + 6 * λ * Δ)) ^ m := by
    unfold lateMass
    rw [show -(m : ℝ) * (2 * λ * η + 6 * λ * Δ) =
      (m : ℝ) * (-(2 * λ * η + 6 * λ * Δ)) by ring, Real.exp_natCast_mul]
  rw [he]
  exact hp

/-- The Kingman mean lengths from 2,3,4 lineages are bounded by the 4-lineage mean. -/
theorem post_root_length_exact {λ : ℝ} (hλ : λ ≠ 0) :
    postRootLengthBound λ = 11 / (3 * λ) := by
  unfold postRootLengthBound
  field_simp [hλ]
  <;> ring

theorem smaller_post_root_bounds {λ : ℝ} (hλ : 0 < λ) :
    0 ≤ postRootLengthBound λ ∧ 2 / λ ≤ postRootLengthBound λ ∧
      3 / λ ≤ postRootLengthBound λ := by
  rw [post_root_length_exact (ne_of_gt hλ)]
  constructor
  · positivity
  constructor <;> apply (div_le_div_iff₀ hλ (by positivity : 0 < 3 * λ)).2 <;> nlinarith

/-- The standard exponential waiting-time survival, explicitly connected to
Mathlib's exponential probability measure. -/
theorem exponential_tail {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure r).real (Set.Ioi t) = Real.exp (-r * t) := by
  letI := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [← Set.compl_Iic, MeasureTheory.measureReal_compl measurableSet_Iic,
    MeasureTheory.probReal_univ, ← ProbabilityTheory.cdf_eq_real,
    ProbabilityTheory.cdf_expMeasure_eq hr, if_pos ht]
  simp only [neg_mul]
  ring

theorem late_survival_product {λ η Δ : ℝ}
    (hλ : 0 < λ) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) :
    ((ProbabilityTheory.expMeasure λ).real (Set.Ioi η)) ^ 2 *
      (ProbabilityTheory.expMeasure (6 * λ)).real (Set.Ioi Δ) = lateMass λ η Δ 1 := by
  rw [exponential_tail hλ hη, exponential_tail (by positivity : 0 < 6 * λ) hΔ]
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  unfold lateMass
  congr 1
  norm_num
  <;> ring

end
end PointwiseML
