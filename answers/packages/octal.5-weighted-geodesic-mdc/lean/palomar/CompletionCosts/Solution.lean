module

public import CompletionCosts.Main

@[expose] public section

namespace CompletionCostsChallenge

open CompletionCosts
open scoped BigOperators

/-- Proposition 1. A rooted ingroup represents the unrooted tree
with a common reference taxon attached at its root. -/
theorem retainAll {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    (∃ G : CompletionCosts.Tree α, Completes S g G ∧ splitSides S ∩ splitSides G = eligible S g) ∧
      ∀ G : CompletionCosts.Tree α, Completes S g G → splitSides S ∩ splitSides G ⊆ eligible S g := by
  exact CompletionCosts.retainAll S g species gene subset

/-- Theorem 2, the optimum on one fixed completion support with equal totals. -/
theorem normalizedOptimal {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u : ι → ℝ) (positive : E.Nonempty) (nonneg : ∀ i, 0 ≤ u i) :
    let D := ∑ i ∈ Finset.univ \ E, u i
    let v := redistributed E u
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = ∑ i, u i ∧
    (∑ i, (u i - v i)^2) = (∑ i ∈ Finset.univ \ E, (u i)^2) + D^2/(E.card : ℝ) ∧
    (∑ i, |u i - v i|) = 2*D ∧
    ∀ z : ι → ℝ, (∀ i, i ∉ E → z i = 0) → (∀ i, 0 ≤ z i) →
      (∑ i, z i) = (∑ i, u i) →
      (∑ i, (u i - v i)^2) ≤ (∑ i, (u i - z i)^2) ∧
      (∑ i, |u i - v i|) ≤ (∑ i, |u i - z i|) := by
  exact CompletionCosts.normalizedOptimal E u positive nonneg

/-- Theorem 3, metric comparison in split coordinates; the upper bound
comes from the straight segment in the reference orthant. -/
theorem closestFace {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (injective : Function.Injective coords)
    (F : Finset ι) (T P : β) (admissible : Set β) (point : P ∈ admissible)
    (vanish : ∀ x ∈ admissible, ∀ i ∈ F, coords x i = 0)
    (keep : ∀ i ∉ F, coords P i = coords T i)
    (ambient : ∀ x : β, (∑ i, (coords T i - coords x i)^2) ≤ (dist T x)^2)
    (segment : (dist T P)^2 = ∑ i ∈ F, (coords T i)^2) :
    ∀ x ∈ admissible, dist T P ≤ dist T x ∧ (dist T x = dist T P → x = P) := by
  exact CompletionCosts.closestFace coords injective F T P admissible point vanish keep ambient segment

/-- Theorem 4, reference-clade-wise lower bound for every completion. -/
theorem lineageLower {α : Type*} [DecidableEq α] (S g G : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) (completion : Completes S g G)
    (C : Finset α) (clade : C ∈ clusters S) :
    max 1 (lineageCount g (C ∩ labels g)) ≤ lineageCount G C := by
  exact CompletionCosts.lineageLower S g G species gene subset completion C clade

/-- Theorem 4, one completion attains the lower bound on every branch. -/
theorem lineageAttains {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    ∃ G : CompletionCosts.Tree α, Completes S g G ∧
      ∀ C ∈ clusters S, lineageCount G C = max 1 (lineageCount g (C ∩ labels g)) := by
  exact CompletionCosts.lineageAttains S g species gene subset

/-- Theorem 4, optimization of any nonnegative weighting of the exact
reference-branch excess-lineage counts. -/
theorem mdcOptimal {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) (w : Finset α → ℝ) (nonneg : ∀ C, 0 ≤ w C) :
    ∃ G : CompletionCosts.Tree α, Completes S g G ∧
      mdcCost S G w = (∑ C ∈ (clusters S).erase (labels S),
        w C * ((max 1 (lineageCount g (C ∩ labels g)) : ℝ) - 1)) ∧
      ∀ H : CompletionCosts.Tree α, Completes S g H → mdcCost S G w ≤ mdcCost S H w := by
  exact CompletionCosts.mdcOptimal S g species gene subset w nonneg

end CompletionCostsChallenge
