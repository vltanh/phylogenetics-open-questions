module

public import HeterotachyAlignment.Defs

public section

namespace HeterotachyAlignment

/-- Theorem 1, every proper leaf subset has the same law. -/
theorem proper_marginals {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (S : Finset Leaf) (hS : S ≠ Finset.univ)
    (x : Pattern α) :
    mixed M σ S x = baseline M S x := by
  sorry

/-- Theorem 1, the full pattern has only the fourth-order interaction term. -/
theorem full_interaction {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x : Pattern α) :
    mixed M σ Finset.univ x = baseline M Finset.univ x + σ * interaction M x := by
  sorry

/-- Theorem 1, the interaction for a constant pattern is strictly positive. -/
theorem constant_interaction_pos {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    0 < interaction M (fun _ => b) := by
  sorry

/-- Theorem 2, posterior odds shift by the full-column likelihood ratio. -/
theorem odds_multiplier {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (prior : AlignmentPrior) (x : Pattern α) :
    odds prior (mixed M σ) x / odds prior (baseline M) x =
      mixed M σ Finset.univ x / baseline M Finset.univ x := by
  sorry

/-- Theorem 2, the three posterior probabilities are strictly ordered at constant data. -/
theorem constant_posterior_order {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (prior : AlignmentPrior) (b : α) :
    posteriorOfFull prior (mixed M (-1)) (fun _ => b) <
      posteriorOfFull prior (baseline M) (fun _ => b) ∧
    posteriorOfFull prior (baseline M) (fun _ => b) <
      posteriorOfFull prior (mixed M 1) (fun _ => b) := by
  sorry

/-- Theorem 3, a strict prior interval reverses decoding and increases true risk. -/
theorem decoding_reversal_and_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) (prior : ℝ)
    (hlo : M.freq b ^ 4 /
        (M.freq b ^ 4 + mixed M 1 Finset.univ (fun _ => b)) < prior)
    (hhi : prior <
      M.freq b ^ 4 / (M.freq b ^ 4 + baseline M Finset.univ (fun _ => b))) :
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    ¬ homogeneous (fun _ => b) ∧ correct (fun _ => b) ∧
      prior * mixed M 1 Finset.univ (fun _ => b) - (1 - prior) * M.freq b ^ 4 ≤
        risk M prior homogeneous - risk M prior correct := by
  sorry

/-- Theorem 3, explicit loss lower bound at the midpoint in likelihood. -/
theorem midpoint_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    let p := baseline M Finset.univ (fun _ => b)
    let d := mixed M 1 Finset.univ (fun _ => b) - p
    let v := M.freq b ^ 4
    let prior := v / (v + p + d / 2)
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    prior * d / 2 ≤ risk M prior homogeneous - risk M prior correct := by
  sorry

end HeterotachyAlignment
