module

public import ExchangeableClades.Defs

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExchangeableClades

/-- Replace each active lineage token by its actual, possibly unequal-sized descendant block. -/
def expand {α β : Type*} [DecidableEq α] (desc : β → Block α) (B : Block β) : Block α :=
  B.biUnion desc

def DisjointDescendants {α β : Type*} [DecidableEq α] (desc : β → Block α) : Prop :=
  ∀ i j, i ≠ j → Disjoint (desc i) (desc j)

/-- Marginal clade probability for an arbitrary finite weighted genealogy law. -/
def cladeProbability {α Ω : Type*} [DecidableEq α] [Fintype Ω]
    (p : Ω → ℝ) (H : Ω → Forest α) (C : Block α) : ℝ :=
  ∑ ω, if C ∈ H ω then p ω else 0

/-- The finite triple-cut law: resolved genealogy components plus explicit uniform-merger
continuations for components where the three lineages remain separate at the species cut. -/
def cutScore {α β Ω Ξ : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype β] [Fintype Ω] [Fintype Ξ] {r : ℕ}
    (p : Ω → ℝ) (H : Ω → Forest α) (q : Ξ → ℝ)
    (s : Ξ → Schedule β r) (tag : Ξ → α → β) (a b : α) : ℝ :=
  (∑ ω, p ω * (sharedClades (H ω) a b : ℝ)) +
  ∑ ξ, q ξ * weightedScore (s ξ) (tag ξ a) (tag ξ b)

end ExchangeableClades
