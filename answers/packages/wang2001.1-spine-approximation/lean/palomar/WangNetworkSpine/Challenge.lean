module

public import WangNetworkSpine.Scores

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
open Finset
open scoped Classical

theorem zero_profile_member {n m : ℕ} (M : Matrix n m) (C : Sites m) :
    ∅ ∈ projections M C := by
  sorry

theorem longest_chain_attained {m : ℕ} (profiles : Finset (Sites m)) :
    ∃ p : List (Sites m),
      IsChain profiles p ∧ p.length = chainLength profiles := by
  sorry

theorem single_path_lower {m : ℕ} (R : Finset (Sites m))
    (path : List (Sites m)) (hpath : IsChain R path)
    (exceptions : Finset (Sites m))
    (hcover : ∀ p ∈ R, p ∈ path ∨ p ∈ exceptions) :
    spineCost R ≤ exceptions.card := by
  sorry

theorem one_spine_realizes {n m : ℕ} (M : Matrix n m) :
    Achievable M (spineCost (projections M Finset.univ)) := by
  sorry

theorem schedule_exists {m : ℕ} (S : Finset (Sites m)) (e : ∅ ∈ S) :
    ∃ r k, Schedule S r k := by
  sorry

theorem schedule_lower {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) (N : Network n m) (h : Realizes N M) :
    r ≤ cost N ∧ 2*k + 3*r^2 ≤ (18*cost N + 3)*r := by
  sorry

theorem schedule_upper {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) : ∃ c, Achievable M c ∧ c ≤ k := by
  sorry

theorem general_ratio {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) :
    r ≤ optimum M ∧ ∃ c, Achievable M c ∧ c ≤ k ∧
      2*c^2 ≤ spineCost (projections M univ) * optimum M * (15 * optimum M + 3) ∧
      c^2 ≤ 9 * spineCost (projections M univ) * (optimum M)^2 := by
  sorry

theorem recoding_transfer {n m j : ℕ} (M : Matrix n m) (R : Matrix n j)
    (f : Fin j → Option (Fin m)) (e : recodes M R f) (k : ℕ) (h : Achievable M k) :
    Achievable R k := by
  sorry

theorem compress {n m : ℕ} (M : Matrix n m) :
    ∃ j, ∃ R : Matrix n j, Nonredundant R ∧ (∃ f, recodes M R f) ∧
      (∃ g, recodes R M g) ∧ optimum M = optimum R := by
  sorry

theorem partition_exists {n m : ℕ} (M : Matrix n m) :
    ∃ parts, ConflictPartition M parts := by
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

theorem decomposed_spines_realize {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Achievable M (decomposedCost M parts) := by
  sorry

theorem projected_haplotype_lower {n m : ℕ} (M : Matrix n m)
    (C : Sites m) (N : Network n m) (h : Realizes N M) :
    (projections M C).card ≤ 1 + C.card + cost N := by
  sorry

theorem separated_lower {n m : ℕ} (M : Matrix n m) (T : Finset (Sites m))
    (hsep : separated M T) (hv : ∀ C ∈ T, visible M univ C)
    (N : Network n m) (h : Realizes N M) : T.card ≤ cost N := by
  sorry

theorem published_conflict_component_lower {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (N : Network n m) (h : Realizes N M) :
    (nontrivial parts).card ≤ cost N := by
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

theorem aggregate_lower {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (N : Network n m) (h : Realizes N M) :
    aggregate M parts ≤ cost N ∧ (0 < aggregate M parts → aggregate M parts < cost N) := by
  sorry

theorem span_bound {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    decomposedCost M parts ≤ span parts + aggregate M parts ∧
    (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
       span parts ≤ d * (nontrivial parts).card) := by
  sorry

theorem combined_ratio {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (T : Finset (Sites m)) (hs : separated M T) (hw : ∀ C ∈ T, visible M univ C)
    (r k : ℕ) (t : Schedule (projections M univ) r k) :
    let B := certBound M parts T r k
    B ≤ optimum M ∧ ∃ c, Achievable M c ∧ c ≤ approxCost M parts ∧ c ≤ k ∧
      2*k + 3*r^2 ≤ (18*B+3)*r ∧ 2*c^2 ≤ approxCost M parts * B * (15*B + 3) ∧
      c^2 ≤ 9 * approxCost M parts * B^2 ∧
      c ≤ span parts + B ∧
      (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
        c ≤ min (2^d-2) (d+1) * B) := by
  sorry

end WangNetworkSpineChallenge
