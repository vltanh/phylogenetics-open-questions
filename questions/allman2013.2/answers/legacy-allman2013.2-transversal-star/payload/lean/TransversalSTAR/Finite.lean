import TransversalSTAR.Defs

namespace TransversalSTAR

open scoped BigOperators

section Indicator

@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  classical
  by_cases hp : p <;> simp [ind, hp]

theorem prod_ind {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (∏ i, ind (p i)) = ind (∀ i, p i) := by
  classical
  by_cases h : ∀ i, p i
  · simp [ind, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [show (∏ j, ind (p j)) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind, hi])]
    simp [ind, h]

end Indicator

section ProductLaw

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]

theorem product_expectation (q f : σ → α → ℝ) :
    (∑ u : σ → α, jointWeight q u * ∏ s, f s (u s)) =
      ∏ s, ∑ a, q s a * f s a := by
  classical
  simp only [jointWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun s a => q s a * f s a)).symm

theorem joint_mass (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1) :
    (∑ u : σ → α, jointWeight q u) = 1 := by
  classical
  simpa [hq] using product_expectation q (fun _ _ => 1)

theorem joint_nonneg (q : σ → α → ℝ) (hq : ∀ s a, 0 ≤ q s a) (u : σ → α) :
    0 ≤ jointWeight q u := by
  exact Finset.prod_nonneg (fun s _ => hq s (u s))

end ProductLaw

section RaoBlackwell

variable {Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]

theorem row_decomposition (q f : U → ℝ) (hq : ∑ u, q u = 1) (μ : ℝ) :
    (∑ u, q u * (f u - μ) ^ 2) =
      ((∑ u, q u * f u) - μ) ^ 2 +
        ∑ u, q u * (f u - ∑ v, q v * f v) ^ 2 := by
  let m : ℝ := ∑ u, q u * f u
  have hc : (∑ u, q u * (f u - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul]
    exact sub_self m
  have he (u : U) : q u * (f u - μ) ^ 2 =
      q u * (f u - m) ^ 2 + (2 * (m - μ)) * (q u * (f u - m)) +
        q u * (m - μ) ^ 2 := by ring
  calc
    (∑ u, q u * (f u - μ) ^ 2) =
        ∑ u, (q u * (f u - m) ^ 2 +
          (2 * (m - μ)) * (q u * (f u - m)) + q u * (m - μ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro u _
            exact he u
    _ = (∑ u, q u * (f u - m) ^ 2) +
          2 * (m - μ) * (∑ u, q u * (f u - m)) + (∑ u, q u) * (m - μ) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ((∑ u, q u * f u) - μ) ^ 2 +
          ∑ u, q u * (f u - ∑ v, q v * f v) ^ 2 := by
            rw [hc, hq]
            dsimp [m]
            ring

/-- Exact finite conditional-variance decomposition, for any common target. -/
theorem risk_decomposition (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    sampledRisk p q f μ = projectedRisk p q f μ + residualRisk p q f := by
  unfold sampledRisk projectedRisk residualRisk conditionalMean
  calc
    (∑ ω, p ω * ∑ u, q ω u * (f ω u - μ)^2) =
        ∑ ω, p ω * (((∑ u, q ω u * f ω u) - μ)^2 +
          ∑ u, q ω u * (f ω u - ∑ v, q ω v * f ω v)^2) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [row_decomposition (q ω) (f ω) (hq ω) μ]
    _ = (∑ ω, p ω * ((∑ u, q ω u * f ω u) - μ)^2) +
        ∑ ω, p ω * ∑ u, q ω u * (f ω u - ∑ v, q ω v * f ω v)^2 := by
            simp only [mul_add, Finset.sum_add_distrib]

theorem risk_domination (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    projectedRisk p q f μ ≤ sampledRisk p q f μ := by
  rw [risk_decomposition p q f hq μ]
  have hr : 0 ≤ residualRisk p q f := by
    unfold residualRisk
    apply Finset.sum_nonneg
    intro ω _
    apply mul_nonneg (hp ω)
    apply Finset.sum_nonneg
    intro u _
    exact mul_nonneg (hq0 ω u) (sq_nonneg _)
  linarith

theorem conditional_mean_contrast (q : Ω → U → ℝ) (X : Ω → U → K → ℝ)
    (c : K → ℝ) (ω : Ω) :
    conditionalMean q (contrast c X) ω =
      ∑ k, c k * conditionalMean q (fun ω u => X ω u k) ω := by
  classical
  unfold conditionalMean contrast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Every linear contrast improves simultaneously; equivalently, covariance Loewner order. -/
theorem contrast_domination (p : Ω → ℝ) (q : Ω → U → ℝ) (X : Ω → U → K → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (c : K → ℝ) (μ : ℝ) :
    (∑ ω, p ω * ((∑ k, c k * conditionalMean q (fun ω u => X ω u k) ω) - μ)^2)
      ≤ sampledRisk p q (contrast c X) μ := by
  simpa only [projectedRisk, conditional_mean_contrast] using
    risk_domination p q (contrast c X) hp hq0 hq μ

end RaoBlackwell

section Pushforward

variable {Ω U τ J : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    [Fintype J]

theorem pushforward_expectation (p : Ω → ℝ) (q : Ω → U → ℝ)
    (r : Ω → U → τ) (f : τ → ℝ) :
    (∑ ω, p ω * conditionalMean q (fun ω u => f (r ω u)) ω) =
      ∑ t, pushforward p q r t * f t := by
  classical
  unfold pushforward conditionalMean
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [ind, mul_assoc, ← Finset.mul_sum]

/--
The hypothesis is the full induced-tree law, not the desired equality of moments.
For MSC data it is supplied by the published sampling-consistency property.
-/
theorem mean_from_common_restriction_law (p : Ω → ℝ) (q : Ω → U → ℝ)
    (r : Ω → U → τ) (P : τ → ℝ) (hP : pushforward p q r = P) (f : τ → ℝ) :
    (∑ ω, p ω * conditionalMean q (fun ω u => f (r ω u)) ω) = ∑ t, P t * f t := by
  rw [pushforward_expectation, hP]

/-- Deterministic locus weights preserve the common target, even with different schemes. -/
theorem weighted_common_mean (w : J → ℝ) (a : J → ℝ) (μ : ℝ)
    (hw : ∑ j, w j = 1) (ha : ∀ j, a j = μ) :
    (∑ j, w j * a j) = μ := by
  simp_rw [ha]
  rw [← Finset.sum_mul, hw, one_mul]

/-- Strict rooted-triple margins survive entrywise perturbations. -/
theorem triple_margin (a b ahat bhat ε gap : ℝ)
    (hg : a + gap ≤ b) (he : 2 * ε < gap)
    (ha : |ahat - a| ≤ ε) (hb : |bhat - b| ≤ ε) : ahat < bhat := by
  have h1 := (abs_le.mp ha).2
  have h2 := (abs_le.mp hb).1
  linarith

end Pushforward

end TransversalSTAR
