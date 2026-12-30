module

public import WangNetworkSpine.Aggregate
public import WangNetworkSpine.Scores
public import WangNetworkSpine.Laminar

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

variable {parts : Finset (Sites m)}

lemma attained (M : Matrix n m) : Achievable M (optimum M) :=
  Nat.sInf_mem (s := {k | Achievable M k}) ⟨_,Proof.one_spine_realizes M⟩

lemma Achievable.bound (t : Achievable M k) : optimum M ≤ k :=
  Nat.sInf_le (s := {k | Achievable M k}) t

lemma Achievable.min (t : Achievable M k) (u : Achievable M h) : Achievable M (min k h) := by
  rcases le_total k h with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

lemma lower_cost (hm : Nonredundant M) (hp : ConflictPartition M parts) :
    lowerBound M parts ≤ optimum M := by
  obtain ⟨N,t,b⟩ := attained M
  rw [← b]
  refine max_le (Proof.published_conflict_component_lower M hm parts hp N t)
    (max_le ?_ (Finset.sup_le_iff.mpr ?_))
  · have q := Proof.projected_haplotype_lower M univ N t
    rw [card_univ,Fintype.card_fin] at q
    omega
  · intro C _
    have q := Proof.projected_haplotype_lower M C N t
    omega

lemma width_cost (hm : Nonredundant M) (hp : ConflictPartition M parts)
    (d : ℕ) (e : ∀ C ∈ nontrivial parts, C.card ≤ d) :
    decomposedCost M parts ≤ (2^d - 2) * (nontrivial parts).card := by
  rw [mul_comm,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro C c
  have a : projections M C ⊆ C.powerset := fun _ u => mem_powerset.mpr (profile_subset u)
  have l := card_le_card a
  rw [card_powerset] at l
  have r := l.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (e _ c))
  have t := chain_lb (part_active hm hp (nontriv_iff.mp c).1)
  unfold spineCost
  omega

/-- `thm:cert` Comparing the spine constructions certifies the width guarantee. -/
theorem Proof.certified_approximation {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Achievable M (approxCost M parts) ∧
    lowerBound M parts ≤ optimum M ∧ optimum M ≤ approxCost M parts ∧
    (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
      approxCost M parts ≤ (2 ^ d - 2) * lowerBound M parts) := by
  have a := (Proof.one_spine_realizes M).min (Proof.decomposed_spines_realize M hnorm parts hp)
  refine ⟨a,lower_cost hnorm hp,a.bound,fun d e => ?_⟩
  exact (min_le_right _ _).trans ((width_cost hnorm hp d e).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)))

/-- `thm:saturated` A saturated global spine attains the projected profile bound. -/
theorem Proof.exact_saturated_chain {n m : ℕ} (M : Matrix n m)
    (h : chainLength (projections M Finset.univ) = m + 1) :
    optimum M = (projections M Finset.univ).card - m - 1 := by
  have a := (Proof.one_spine_realizes M).bound
  unfold spineCost at a
  obtain ⟨N,t,b⟩ := attained M
  have q := Proof.projected_haplotype_lower M univ N t
  rw [card_univ,Fintype.card_fin] at q
  omega

/-- `thm:one` A unit cost on each conflicting component attains the component bound. -/
theorem Proof.exact_one_per_component {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (hone : ∀ C ∈ nontrivial parts, spineCost (projections M C) = 1) :
    optimum M = (nontrivial parts).card := by
  have a := (Proof.decomposed_spines_realize M hnorm parts hp).bound
  rw [decomposedCost,sum_const_nat hone,mul_one] at a
  obtain ⟨N,t,b⟩ := attained M
  have q := Proof.published_conflict_component_lower M hnorm parts hp N t
  omega

/-- `thm:linear` The decomposed cost exceeds the total conflicting width by at most the aggregate excess. -/
theorem Proof.span_bound {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    decomposedCost M parts ≤ span parts + aggregate M parts ∧
    (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
       span parts ≤ d * (nontrivial parts).card) := by
  constructor
  · unfold span decomposedCost aggregate
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro C c
    have y := chain_lb (part_active hnorm hp (nontriv_iff.mp c).1)
    unfold spineCost
    omega
  · intro d e
    rw [mul_comm,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ e

end
end WangNetworkSpineChallenge
