module

public import CSMCConcentration.Defs

set_option autoImplicit false

public section

namespace CSMCConcentration

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

theorem propagated_bounded (d : Model S) (j : ℕ) (f : S → ℝ) (M B : ℝ)
    (hf : Bounded f M) (hw : ∀ x y, 0 ≤ d.weight j x y ∧ d.weight j x y ≤ B) :
    Bounded (Q d j f) (B*M) := by
  sorry

theorem semigroup_bounded (d : Model S) (R n j : ℕ) (f : S → ℝ) (M B : ℝ)
    (hf : Bounded f M) (hw : BoundedWeights d R B) (hRank : j+n ≤ R) :
    Bounded (semigroup d n j f) (M*B^n) := by
  sorry

omit [MeasurableSpace Ω] in
theorem estimate_mass_bounds (d : Model S) (a : Draws S Ω) (N R r : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hw : BoundedWeights d R B) (hr : r ≤ R) (ω : Ω) :
    0 ≤ estimate d a N r one ω ∧ estimate d a N r one ω ≤ B^r := by
  sorry

omit [MeasurableSpace Ω] in
theorem estimate_relative_bound (d : Model S) (a : Draws S Ω) (N R r : ℕ) (B M : ℝ)
    (f : S → ℝ) (hB : 0 ≤ B) (hw : BoundedWeights d R B)
    (hr : r ≤ R) (hb : Bounded f M) (ω : Ω) :
    |estimate d a N r f ω| ≤ M * estimate d a N r one ω := by
  sorry

theorem semigroup_snoc (d : Model S) (n j : ℕ) (f : S → ℝ) :
    semigroup d (n+1) j f = semigroup d n j (Q d (j+n) f) := by
  sorry

omit [MeasurableSpace Ω] in
theorem propagation_telescope (d : Model S) (a : Draws S Ω) (N R : ℕ) (f : S → ℝ) (ω : Ω) :
    estimate d a N R f ω - exactValue d R f =
      ∑ r ∈ Finset.range R,
        let g := semigroup d (R-(r+1)) (r+1) f
        estimate d a N (r+1) g ω - estimate d a N r (Q d r g) ω := by
  sorry

theorem rank_marginal_law (μ : Measure Ω) (d : Model S) (a : Draws S Ω) (R N r : ℕ)
    (hs : MultinomialDraws μ d a R) (hr : r < R) (i : Fin (N+1))
    (g : S → S → ℝ) (hg : Measurable (Function.uncurry g))
    (hBound : ∃ C : ℝ, ∀ x y, |g x y| ≤ C)
    (A : Set Ω) (hA : @MeasurableSet Ω (a.past N r) A)
    (hMass : ∀ ω ∈ A, 0 < estimate d a N r one ω) :
    (∫ ω in A, g (a.parent N r i ω) (a.child N r i ω) ∂μ) =
      ∫ ω in A, estimate d a N r (applyKernel d r g) ω / estimate d a N r one ω ∂μ := by
  sorry

theorem normalized_error (denominator exactMass estimate numerator target t : ℝ)
    (hMass : 0 < exactMass) (hGood : |denominator-exactMass| < exactMass/2)
    (ht : 0 ≤ t) (hDeviation : t ≤ |estimate/denominator - target|)
    (hCentered : numerator = estimate - target*denominator) :
    t*exactMass/2 ≤ |numerator| := by
  sorry

omit [MeasurableSpace Ω] in
theorem estimate_centered (d : Model S) (a : Draws S Ω) (N r : ℕ) (f : S → ℝ)
    (c : ℝ) (ω : Ω) :
    estimate d a N r (fun x => f x-c) ω =
      estimate d a N r f ω - c*estimate d a N r one ω := by
  sorry

theorem posterior_tail_decomposition (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Model S) (a : Draws S Ω) (N R : ℕ) (f : S → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hMass : 0 < exactValue d R one) :
    μ.real {ω | t ≤ |posteriorEstimate d a N R f ω-posterior d R f|} ≤
      μ.real {ω | exactValue d R one/2 ≤ |estimate d a N R one ω-exactValue d R one|} +
      μ.real {ω | t*exactValue d R one/2 ≤
        |estimate d a N R (fun x => f x-posterior d R f) ω|} := by
  sorry

theorem subgaussian_absolute_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (c : ℝ≥0) (hX : HasSubgaussianMGF X c μ) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t^2/(2*c)) := by
  sorry

theorem conditional_increment_tail [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (Y : ℕ → Ω → ℝ) (c : ℝ≥0) (R : ℕ)
    (hAdapted : StronglyAdapted ℱ Y) (hZero : HasSubgaussianMGF (Y 0) c μ)
    (hIncrements : ∀ i < R-1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) c μ)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ Finset.range R, Y i ω|} ≤
      2 * Real.exp (-t^2/(2*((R : ℝ)*c))) := by
  sorry

theorem conditional_particle_tail [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (d : Model S) (a : Draws S Ω) (N R : ℕ) (f : S → ℝ) (M B : ℝ)
    (Y : ℕ → Ω → ℝ) (c : ℝ≥0) (hc : (c : ℝ) = M^2*B^(2*R)/((N : ℝ)+1))
    (hSteps : ∀ r < R, ∀ ω,
      let g := semigroup d (R-(r+1)) (r+1) f
      Y r ω = estimate d a N (r+1) g ω - estimate d a N r (Q d r g) ω)
    (hAdapted : StronglyAdapted ℱ Y) (hZero : HasSubgaussianMGF (Y 0) c μ)
    (hIncrements : ∀ i < R-1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) c μ)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |estimate d a N R f ω - exactValue d R f|} ≤
      2 * Real.exp (-(((N : ℝ)+1)*t^2)/(2*R*M^2*B^(2*R))) := by
  sorry

theorem almost_sure_from_summable_tails (μ : Measure Ω) (X : ℕ → Ω → ℝ) (v : ℝ)
    (hTail : ∀ t : ℝ, 0 < t → (∑' N, μ {ω | t ≤ |X N ω - v|}) ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => X N ω) atTop (nhds v) := by
  sorry

theorem independent_batch_variance (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    (X : Fin (N+1) → Ω → ℝ) (v Z : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hV : ∀ i, variance (X i) μ = v)
    (hInd : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) :
    variance (fun ω => Z * (∑ i, X i ω) / ((N : ℝ)+1)) μ =
      Z^2*v / ((N : ℝ)+1) := by
  sorry

end CSMCConcentration
