module

public import WangNetworkSpine

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
open Finset
open scoped Classical

theorem zero_profile_member {n m : ℕ} (M : Matrix n m) (C : Sites m) :
    ∅ ∈ projections M C := by
  exact Proof.zero_profile_member M C

theorem longest_chain_attained {m : ℕ} (profiles : Finset (Sites m)) :
    ∃ p : List (Sites m),
      IsChain profiles p ∧ p.length = chainLength profiles := by
  exact Proof.longest_chain_attained profiles

theorem single_path_lower {m : ℕ} (R : Finset (Sites m))
    (path : List (Sites m)) (hpath : IsChain R path)
    (exceptions : Finset (Sites m))
    (hcover : ∀ p ∈ R, p ∈ path ∨ p ∈ exceptions) :
    spineCost R ≤ exceptions.card := by
  exact Proof.single_path_lower R path hpath exceptions hcover

theorem one_spine_realizes {n m : ℕ} (M : Matrix n m) :
    Achievable M (spineCost (projections M Finset.univ)) := by
  exact Proof.one_spine_realizes M

theorem schedule_exists {m : ℕ} (S : Finset (Sites m)) (e : ∅ ∈ S) :
    ∃ r k, Schedule S r k := by
  exact Proof.schedule_exists S e

theorem schedule_lower {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) (N : Network n m) (h : Realizes N M) :
    r ≤ cost N ∧ 2*k + 3*r^2 ≤ (18*cost N + 3)*r := by
  exact Proof.schedule_lower M r k t N h

theorem schedule_upper {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) : ∃ c, Achievable M c ∧ c ≤ k := by
  exact Proof.schedule_upper M r k t

theorem general_ratio {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) :
    r ≤ optimum M ∧ ∃ c, Achievable M c ∧ c ≤ k ∧
      2*c^2 ≤ spineCost (projections M univ) * optimum M * (15 * optimum M + 3) ∧
      c^2 ≤ 9 * spineCost (projections M univ) * (optimum M)^2 := by
  exact Proof.general_ratio M r k t

theorem recoding_transfer {n m j : ℕ} (M : Matrix n m) (R : Matrix n j)
    (f : Fin j → Option (Fin m)) (e : recodes M R f) (k : ℕ) (h : Achievable M k) :
    Achievable R k := by
  exact Proof.recoding_transfer M R f e k h

theorem compress {n m : ℕ} (M : Matrix n m) :
    ∃ j, ∃ R : Matrix n j, Nonredundant R ∧ (∃ f, recodes M R f) ∧
      (∃ g, recodes R M g) ∧ optimum M = optimum R := by
  exact Proof.compress M

theorem partition_exists {n m : ℕ} (M : Matrix n m) :
    ∃ parts, ConflictPartition M parts := by
  exact Proof.partition_exists M

theorem off_component_support {n m : ℕ} (M : Matrix n m)
    (C : Sites m) (hC : C.Nonempty)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, InsideWalk M C x y)
    (d : Fin m) (hcomp : ∀ x ∈ C, ¬ conflicts M x d) :
    componentUnion M C ⊆ support M d ∨
      ∃ p : Sites m, support M d ⊆ fibre M C p := by
  exact Proof.off_component_support M C hC hconn d hcomp

theorem attachment_family_laminar {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Laminar (clusters M parts) ∧
      ∀ C ∈ nontrivial parts, ∀ D ∈ nontrivial parts,
        componentUnion M C = componentUnion M D → C = D := by
  exact Proof.attachment_family_laminar M hnorm parts hp

theorem fibre_children_exact {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (C : Sites m) (hc : C ∈ nontrivial parts) :
    ∀ D : Labels n,
      childOf (clusters M parts) D (componentUnion M C) ↔ D ∈ fibres M C := by
  exact Proof.fibre_children_exact M hnorm parts hp C hc

theorem decomposed_spines_realize {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Achievable M (decomposedCost M parts) := by
  exact Proof.decomposed_spines_realize M hnorm parts hp

theorem projected_haplotype_lower {n m : ℕ} (M : Matrix n m)
    (C : Sites m) (N : Network n m) (h : Realizes N M) :
    (projections M C).card ≤ 1 + C.card + cost N := by
  exact Proof.projected_haplotype_lower M C N h

theorem separated_lower {n m : ℕ} (M : Matrix n m) (T : Finset (Sites m))
    (hsep : separated M T) (hv : ∀ C ∈ T, visible M univ C)
    (N : Network n m) (h : Realizes N M) : T.card ≤ cost N := by
  exact Proof.separated_lower M T hsep hv N h

theorem published_conflict_component_lower {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (N : Network n m) (h : Realizes N M) :
    (nontrivial parts).card ≤ cost N := by
  exact Proof.published_conflict_component_lower M hnorm parts hp N h

theorem certified_approximation {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Achievable M (approxCost M parts) ∧
    lowerBound M parts ≤ optimum M ∧ optimum M ≤ approxCost M parts ∧
    (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
      approxCost M parts ≤ (2 ^ d - 2) * lowerBound M parts) := by
  exact Proof.certified_approximation M hnorm parts hp

theorem exact_saturated_chain {n m : ℕ} (M : Matrix n m)
    (h : chainLength (projections M Finset.univ) = m + 1) :
    optimum M = (projections M Finset.univ).card - m - 1 := by
  exact Proof.exact_saturated_chain M h

theorem exact_one_per_component {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (hone : ∀ C ∈ nontrivial parts, spineCost (projections M C) = 1) :
    optimum M = (nontrivial parts).card := by
  exact Proof.exact_one_per_component M hnorm parts hp hone

theorem aggregate_lower {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (N : Network n m) (h : Realizes N M) :
    aggregate M parts ≤ cost N ∧ (0 < aggregate M parts → aggregate M parts < cost N) := by
  exact Proof.aggregate_lower M hnorm parts hp N h

theorem span_bound {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    decomposedCost M parts ≤ span parts + aggregate M parts ∧
    (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
       span parts ≤ d * (nontrivial parts).card) := by
  exact Proof.span_bound M hnorm parts hp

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
  exact Proof.combined_ratio M hnorm parts hp T hs hw r k t

end WangNetworkSpineChallenge
