import LossSpecies.Defs

set_option autoImplicit false

open scoped BigOperators

namespace LossSpecies

open Finset

theorem local_map_iff {S : Tree} {X D : Taxa} (species : SpeciesOn S X) (nonempty : D.Nonempty)
    {u : Fin S.size} (internal : (S.child u).Nonempty) :
    LocalMap (desc S u) (speciesParts S u) D ↔ Maps S D u := by
  sorry

theorem localDecomposition {X : Taxa} {G S : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) :
    sourceLoss G S =
      ∑ u : Fin S.size,
        if (S.child u).Nonempty then localLoss G (desc S u) (speciesParts S u) else 0 := by
  sorry

theorem totalDecomposition {X : Taxa} {genes : List Tree} {S : Tree}
    (hg : ∀ G ∈ genes, GeneOn G X) (hs : SpeciesOn S X) :
    totalSource genes S = ∑ u : Fin S.size,
      if (S.child u).Nonempty then totalLocal genes (desc S u) (speciesParts S u) else 0 := by
  sorry

theorem restrict_capacity_history {t : PCC} {P : Taxa} {n : ℕ} {exactDups : Bool}
    (h : CapacityHistory exactDups t P n) (K : Taxa) (covers : t.support ⊆ K) :
    ∃ m ≤ n, CapacityHistory exactDups t (P ∩ K) m := by
  sorry

theorem normalize_capacity_history {t : PCC} {P : Taxa} {n : ℕ}
    (h : CapacityHistory false t P n) : ∃ m ≤ n, CapacityHistory true t P m := by
  sorry

theorem capacity_star_history {t : PCC} {P X : Taxa} {n : ℕ}
    (h : CapacityHistory false t P n) (sub : P ⊆ X) :
    ∃ m ≤ n + charge (X \ P), History t (X \ t.support) m := by
  sorry

theorem literal_history_minimum (t : PCC) (F : Taxa) :
    ∃ n, History t F n ∧ ∀ m, History t F m → n ≤ m := by
  sorry

theorem independent_child_minima {ι : Type} [Fintype ι]
    (rootCost : ℕ) (costs : ι → Set ℕ) (best : ι → Option ℕ)
    (minimum : ∀ i, IsMinimum (costs i) (best i)) :
    IsMinimum {n | ∃ child : ι → ℕ, (∀ i, child i ∈ costs i) ∧
      n = rootCost + ∑ i, child i}
      (if ∀ i, (best i).isSome then some (rootCost + ∑ i, (best i).getD 0) else none) := by
  sorry

theorem partition_choice_minimum {P : Type} (costs : P → Set ℕ) (best : P → Option ℕ)
    (minimum : ∀ p, IsMinimum (costs p) (best p))
    (result : Option ℕ) (select : IsMinimum {n | ∃ p, best p = some n} result) :
    IsMinimum {n | ∃ p, n ∈ costs p} result := by
  sorry

theorem minimizing_children_iff {ι : Type} [Fintype ι] (cost best : ι → ℕ)
    (lower : ∀ i, best i ≤ cost i) : (∑ i, cost i) = (∑ i, best i) ↔ ∀ i, cost i = best i := by
  sorry

theorem partition_tie_product {P : Type} [Fintype P]
    (B : P → Type) [∀ p, Fintype (B p)] [∀ p, DecidableEq (B p)]
    (Choice : ∀ p, B p → Type) [∀ p b, Fintype (Choice p b)] :
    Fintype.card (Σ p, ∀ b, Choice p b) = ∑ p, ∏ b, Fintype.card (Choice p b) := by
  sorry

theorem complete_origin_penalty {X : Taxa} {G S : Tree} (hs : SpeciesOn S X)
    (complete : desc G G.root = X) : originPenalty G S = 0 := by
  sorry

theorem complete_star_aggregate {X : Taxa} {genes : List Tree} {S T : Tree}
    (complete : ∀ G ∈ genes, desc G G.root = X) (hs : SpeciesOn S X)
    (bound : ∀ G ∈ genes, sourceLoss G T ≤ sourceLoss G S + originPenalty G S) :
    totalSource genes T ≤ totalSource genes S := by
  sorry

end LossSpecies
