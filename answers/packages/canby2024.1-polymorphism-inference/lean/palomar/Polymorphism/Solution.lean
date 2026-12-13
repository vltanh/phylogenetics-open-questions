import Polymorphism.Definitions

open Filter

namespace Polymorphism

/-- The killed laws converge and the limiting similarity has the paper's strict clock gap. -/
theorem clock_similarity_gap (rates : Rates) (kind : Similarity) (height : ℝ)
    (hheight : 0 < height) :
    ∃ s : ℝ → ℝ,
      (∀ u, 0 ≤ u → u ≤ height →
        Tendsto (fun budget => truncatedScore rates kind budget height u)
          atTop (nhds (s u))) ∧
      (∀ u v, 0 ≤ u → u < v → v ≤ height → clockGap rates kind height u v ≤ s v - s u) := by
  sorry

/-- An entrywise error below half a true triple gap preserves the preferred pair. -/
theorem preserve_close_pairs {α : Type} (clean empirical : α → α → ℝ)
    (gap : ℝ) (herr : ∀ x y, x ≠ y → |empirical x y - clean x y| < gap / 2) :
    closePairsPreserved clean empirical gap := by
  intro x y z hxy hxz hyz h₁ h₂
  have e₁ := abs_lt.mp (herr x y hxy)
  have e₂ := abs_lt.mp (herr x z hxz)
  have e₃ := abs_lt.mp (herr y z hyz)
  constructor <;> linarith

/-- Entrywise likelihood loss after truncating the Poisson expansion. -/
theorem uniformization_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (j : ℕ)
    (hq : stochasticGenerator q) (hr : 0 < r) (ht : 0 ≤ t)
    (hexit : ∀ i, -(q i i) ≤ r) (x y : ι) :
    0 ≤ transition q r t x y - transitionPartial q r t j x y ∧
      transition q r t x y - transitionPartial q r t j x y ≤ omittedMass (r * t) j := by
  have hP : (1 + r⁻¹ • q) ∈ Matrix.rowStochastic ℝ ι := by
    refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
    · intro i k
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases e : i = k
      · subst k
        simp only [↓reduceIte]
        rw [← div_eq_inv_mul, add_div' _ _ _ hr.ne']
        exact div_nonneg (by linarith [hexit i]) hr.le
      · simp only [e, ↓reduceIte, zero_add]
        exact mul_nonneg (inv_nonneg.mpr hr.le) (hq.1 i k e)
    · intro i
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hq.2 i]
      simp
  have hp (i : ℕ) : transitionTerm q r i ∈ Matrix.rowStochastic ℝ ι :=
    pow_mem hP i
  let μ := r * t
  let g := fun i => poissonMass μ i * transitionTerm q r i x y
  have hm (i : ℕ) : 0 ≤ poissonMass μ i := by unfold poissonMass μ; positivity
  have hlo (i : ℕ) : 0 ≤ g i := mul_nonneg (hm i) (Matrix.nonneg_of_mem_rowStochastic (hp i))
  have hhi (i : ℕ) : g i ≤ poissonMass μ i :=
    mul_le_of_le_one_right (hm i) (Matrix.le_one_of_mem_rowStochastic (hp i))
  have hs : HasSum (poissonMass μ) 1 := by
    have h := (NormedSpace.expSeries_div_hasSum_exp μ).mul_left (Real.exp (-μ))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    simp only [← mul_div_assoc] at h
    exact h
  have hg : Summable g := hs.summable.of_nonneg_of_le hlo hhi
  constructor
  · exact sub_nonneg.mpr (hg.sum_le_tsum _ (fun i _ => hlo i))
  · have hb := (hs.summable.sub hg).sum_le_tsum (Finset.range (j+1))
      (fun i _ => sub_nonneg.mpr (hhi i))
    simp only [Finset.sum_sub_distrib] at hb
    rw [hs.summable.tsum_sub hg, hs.tsum_eq] at hb
    change (∑' i, g i) - ∑ i ∈ Finset.range (j+1), g i ≤ omittedMass μ j
    unfold omittedMass
    linarith

/-- Optimizing approximate likelihoods on a finite mesh with a certified error. -/
theorem mesh_maximum {Θ : Type} (likelihood : Θ → ℝ) {k : ℕ}
    (point : Fin k → Θ) (computed : Fin k → ℝ) (best : Fin k) (ε : ℝ)
    (hmesh : ∀ θ, ∃ j, |likelihood θ - likelihood (point j)| ≤ ε / 4)
    (hnumeric : ∀ j, |likelihood (point j) - computed j| ≤ ε / 4)
    (hbest : ∀ j, computed j ≤ computed best) :
    ∀ θ, likelihood θ ≤ likelihood (point best) + ε := by
  intro θ
  obtain ⟨j, h⟩ := hmesh θ
  obtain ⟨_, hθ⟩ := abs_le.mp h
  obtain ⟨_, hj⟩ := abs_le.mp (hnumeric j)
  obtain ⟨hb, _⟩ := abs_le.mp (hnumeric best)
  linarith [hbest j]

/-- Inverse rescaling of rates and forward rescaling of durations preserve each transition. -/
theorem time_rate_symmetry {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t a : ℝ) (ha : 0 < a) (x y : ι) :
    transition (a⁻¹ • q) (r / a) (a * t) x y = transition q r t x y := by
  have hp : r / a * (a * t) = r*t := by field_simp
  have hs : (r / a)⁻¹ • a⁻¹ • q = r⁻¹ • q := by
    rw [smul_smul, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ ha.ne', one_div]
  simp only [transition, transitionTerm, hp, hs]

/-- The contact kernel depends only on the product of its two parameters. -/
theorem susceptibility_symmetry (contact susceptibility r : ℝ) (hr : 0 < r) :
    contactTransmission (r * contact) (susceptibility / r) =
      contactTransmission contact susceptibility := by
  unfold contactTransmission
  field_simp

end Polymorphism
