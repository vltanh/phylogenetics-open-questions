import LossSpecies.Defs

set_option autoImplicit false

open scoped BigOperators

namespace LossSpeciesChallenge

open LossSpecies

theorem localDecomposition {X : Taxa} {G S : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) :
    sourceLoss G S =
      ∑ u : Fin S.size,
        if (S.child u).Nonempty then localLoss G (desc S u) (speciesParts S u) else 0 := by
  sorry

theorem bellmanOptimal {X : Taxa} {genes : List Tree} {allow : Allowed}
    {F : Taxa → Option ℕ}
    (hne : X.Nonempty) (hg : ∀ G ∈ genes, GeneOn G X)
    (hp : ∀ A P Q, P.Perm Q → (allow A P ↔ allow A Q))
    (hf : Bellman genes allow X F) :
    IsMinimum { n | ∃ S : Tree, SpeciesOn S X ∧ AllowedTree allow S ∧
      n = totalSource genes S } (F X) := by
  sorry

theorem optimalCount {X : Taxa} {genes : List Tree} {allow : Allowed}
    {F : Taxa → Option ℕ} {K : Taxa → ℕ}
    (hne : X.Nonempty) (hg : ∀ G ∈ genes, GeneOn G X)
    (hp : ∀ A P Q, P.Perm Q → (allow A P ↔ allow A Q))
    (hf : Bellman genes allow X F) (hk : BellmanCounts genes allow F K X) :
    K X = match F X with
      | none => 0
      | some n => (optimalHierarchies genes allow X n).card := by
  sorry

theorem sourceExpands {X : Taxa} {G S : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) :
    ∃ u : Fin S.size, Maps S (desc G G.root) u ∧
      ∃ H : Capacity G, ValidCapacity H (desc S u) ∧ capacityCost H ≤ sourceLoss G S ∧
        ∀ v, SupportDup G v → H.dup v = true := by
  sorry

theorem removeExtraDuplications {X initial : Taxa} {G : Tree} {H : Capacity G}
    (hg : GeneOn G X) (h : ValidCapacity H initial) :
    ∃ J : Capacity G, ValidCapacity J initial ∧ ExactDups J ∧
      capacityCost J ≤ capacityCost H := by
  sorry

theorem starFromCapacity {X : Taxa} {G S : Tree} {H : Capacity G}
    (hg : GeneOn G X) (hs : SpeciesOn S X) (hstar : Star S)
    (h : ValidCapacity H X) (hd : ExactDups H) :
    sourceLoss G S ≤ capacityCost H := by
  sorry

theorem starLossBound {X : Taxa} {G S T : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) (ht : SpeciesOn T X) (hstar : Star T) :
    sourceLoss G T ≤ sourceLoss G S + originPenalty G S := by
  sorry

theorem completeStarOptimal {X : Taxa} {genes : List Tree} {S T : Tree}
    (hg : ∀ G ∈ genes, GeneOn G X ∧ desc G G.root = X)
    (hs : SpeciesOn S X) (ht : SpeciesOn T X) (hstar : Star T) :
    totalSource genes T ≤ totalSource genes S := by
  sorry

end LossSpeciesChallenge
