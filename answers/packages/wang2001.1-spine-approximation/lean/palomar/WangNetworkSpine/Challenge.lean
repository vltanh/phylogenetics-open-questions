import WangNetworkSpine.Defs

open scoped BigOperators

namespace WangNetworkSpineChallenge

theorem zero_profile_member {n m : ℕ} (M : Matrix n m) (C : Sites m) :
    ∅ ∈ projections M C := by
  sorry

theorem longest_chain_attained {m : ℕ} (profiles : Finset (Sites m)) :
    ∃ p : List (Sites m),
      IsChain profiles p ∧ p.length = chainLength profiles := by
  sorry

theorem one_spine_realizes {n m : ℕ} (M : Matrix n m) :
    Achievable M (spineCost (projections M Finset.univ)) := by
  sorry

theorem single_path_lower {m : ℕ} (R : Finset (Sites m))
    (path : List (Sites m)) (hpath : IsChain R path)
    (exceptions : Finset (Sites m))
    (hcover : ∀ p ∈ R, p ∈ path ∨ p ∈ exceptions) :
    spineCost R ≤ exceptions.card := by
  sorry

theorem off_component_support {n m : ℕ} (M : Matrix n m)
    (C : Sites m) (hC : C.Nonempty)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, InsideWalk M C x y)
    (d : Fin m) (hcomp : ∀ x ∈ C, ¬ conflicts M x d) :
    componentUnion M C ⊆ support M d ∨
      ∃ p : Sites m, support M d ⊆ fibre M C p := by
  sorry

theorem attachment_family_laminar {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Laminar (clusters M parts) ∧
      ∀ C ∈ nontrivial parts, ∀ D ∈ nontrivial parts,
        componentUnion M C = componentUnion M D → C = D := by
  sorry

theorem fibre_children_exact {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (C : Sites m) (hc : C ∈ nontrivial parts) :
    ∀ D : Labels n,
      childOf (clusters M parts) D (componentUnion M C) ↔ D ∈ fibres M C := by
  sorry

theorem projected_haplotype_lower {n m : ℕ} (M : Matrix n m)
    (C : Sites m) (N : Network n m) (h : Realizes N M) :
    (projections M C).card ≤ 1 + C.card + cost N := by
  sorry

theorem published_conflict_component_lower {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (N : Network n m) (h : Realizes N M) :
    (nontrivial parts).card ≤ cost N := by
  sorry

theorem decomposed_spines_realize {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Achievable M (decomposedCost M parts) := by
  sorry

theorem certified_approximation {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Achievable M (approxCost M parts) ∧
    lowerBound M parts ≤ optimum M ∧ optimum M ≤ approxCost M parts ∧
    (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
      approxCost M parts ≤ (2 ^ d - 2) * lowerBound M parts) := by
  sorry

theorem exact_saturated_chain {n m : ℕ} (M : Matrix n m)
    (h : chainLength (projections M Finset.univ) = m + 1) :
    optimum M = (projections M Finset.univ).card - m - 1 := by
  sorry

theorem exact_one_per_component {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (hone : ∀ C ∈ nontrivial parts, spineCost (projections M C) = 1) :
    optimum M = (nontrivial parts).card := by
  sorry

end WangNetworkSpineChallenge
