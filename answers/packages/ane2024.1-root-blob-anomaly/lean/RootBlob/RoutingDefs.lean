module

public import RootBlob.CoalescentDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

noncomputable section

namespace RootBlob.Coalescent

open scoped BigOperators

/-- An actual finite probability vector, used both for parental probabilities
and for latent finite mixtures of such vectors. -/
structure ProbabilityVector (S : Type) [Fintype S] where
  weight : S → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  mass : ∑ s, weight s = 1

/-- Conditional independent parental choices, retaining the entire genealogy
carried by each ancestral lineage. -/
def routingMean {P α : Type} [Fintype P] (p : ProbabilityVector P) :
    List (Tree α) → (List (P × Tree α) → ℝ) → ℝ
  | [], test => test []
  | tree :: rest, test =>
    ∑ parent, p.weight parent *
      routingMean p rest (fun routed => test ((parent, tree) :: routed))

def projectRouting {P α : Type} (keep : α → Bool) (routed : P × Tree α) :
    Option (P × Tree α) :=
  (prune keep routed.2).map (fun tree => (routed.1, tree))

def pruneRouting {P α : Type} (keep : α → Bool) (routed : List (P × Tree α)) :
    List (P × Tree α) := routed.filterMap (projectRouting keep)

/-- A latent parental-probability vector is drawn once, then used for every lineage. -/
def mixtureRoutingMean {H P α : Type} [Fintype H] [Fintype P]
    (latent : ProbabilityVector H) (parent : H → ProbabilityVector P)
    (forest : List (Tree α)) (test : List (P × Tree α) → ℝ) : ℝ :=
  ∑ h, latent.weight h * routingMean (parent h) forest test

end RootBlob.Coalescent
