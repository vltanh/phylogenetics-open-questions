module

public import ContinuousLikelihood.Grid
public import ContinuousLikelihood.Splits
public import ContinuousLikelihood.Quartet
public import ContinuousLikelihood.Likelihood

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- A competing topology missing one of the specified splits is separated in total variation. -/
theorem split_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ) (A : Side n)
    (T : Sides n) (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hi : internal A) (hw : shortPairs p s u A)
    (hT : compatible T) (hQ : quartetLaw T q) (hmiss : A ∉ T) : gap s u ≤ tv p q := by
  sorry

/-- A union bound over the rounded laws controls the probability of excessive likelihood. -/
theorem upper_tail {Ω : Type} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (M : Set (Law Ω)) (G : Finset (Law Ω)) (c W : ℝ)
    (hp : ProbabilityLaw p) (hm : ∀ q ∈ M, ProbabilityLaw q)
    (hg : ∀ q ∈ G, ProbabilityLaw q) (hc : Envelope c M G) :
    independentMass (k := k) p {x | Real.exp W * likelihood p x < score M x} ≤
      (G.card : ℝ) * Real.exp (k * c - W) := by
  sorry

/-- Finite sample error for a continuous supremum missing a protected split. -/
theorem continuous_recovery {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (R : Sides n) (s u b : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hm : 0 < m) (hb : b + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p (family d (fun t => ¬ R ⊆ T t)) b) ≤
      (budget (Fintype.card ι) j r m : ℝ) * Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) := by
  sorry

/-- The near-optimal consensus contains all protected splits and admits the truth into its set. -/
theorem reliable_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u W : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hm : 0 < m) (hk : 0 < k)
    (hW : W / k + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass p (failure L T t₀ R W k) ≤
      (budget (Fintype.card ι) j r m : ℝ) *
        (Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) + Real.exp (k * scale j r m - W)) := by
  sorry

end ContinuousLikelihood
