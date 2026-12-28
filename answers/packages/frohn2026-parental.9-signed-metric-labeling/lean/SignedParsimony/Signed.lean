module

public import SignedParsimony.HybridTerms

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {v : ℕ} {label : Character}

lemma completeBits_valid (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) (x : Assignment) :
    rootedLabeling N binaryStates label (completeBits N label x) := by
  constructor
  · intro v _
    unfold completeBits
    split
    · exact valid _ ‹_›
    cases x v <;> simp [bitVal,binaryStates]
  exact fun _ _ hv => ite_eq_left hv

lemma evaluate_signed (s : SemiSimplex N) (label : Character) (x : Assignment) :
    (signedReduction N label).eval x =
      2 * ((rootCost N (completeBits N label x) +
        tableCost N (binaryTable N label) (completeBits N label x) : ℕ) : ℤ) := by
  rw [eval_pairs,Nat.cast_add,mul_add,tree_terms s.1.1,hybrid_terms s]
  unfold signedReduction
  dsimp only
  simp_rw [sum_add_distrib,sub_mul,sum_sub_distrib]
  unfold whenSet adjacent
  ring

/-- `thm:binary` -/
theorem binary_signed_exact (N : Network) (hN : SemiSimplex N) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) (x : Assignment) :
    ∃ minimum : ℕ,
      attainableMinimum
        (fun A => validLineage N binaryStates label A ∧ agreement N (completeBits N label x) A)
        (ppsCost N) minimum ∧
      (signedReduction N label).eval x = 2 * (minimum : ℤ) := by
  have t := binary_boundary_table N hN label valid
  exact ⟨_,optimal_extension hN (completeBits_valid valid x) t,evaluate_signed hN label x⟩

lemma binary_agreement {A : Lineage} (b : N.Binary) (hv : validLineage N binaryStates label A) :
    ∃ x : Assignment, agreement N (completeBits N label x) A := by
  obtain ⟨x,hx,ha⟩ := base_agreement b hv
  refine ⟨fun v => decide (x v = 1),?_⟩
  intro v hm
  rw [ha _ hm,completeBits]
  by_cases hl : v ∈ N.leaves
  · rw [ite_eq_left hl,hx.2 _ hm hl]
  rw [ite_eq_right hl]
  rcases state_cases (hx.1 _ hm) with h|h <;> simp [h,bitVal]

/-- `thm:binary` -/
theorem binary_budget (N : Network) (hN : SemiSimplex N) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) (k : ℕ) :
    (∃ A, validLineage N binaryStates label A ∧ ppsCost N A ≤ k) ↔
      ∃ x, (signedReduction N label).eval x ≤ 2 * (k : ℤ) := by
  constructor
  · rintro ⟨A,hA,hk⟩
    obtain ⟨x,ag⟩ := binary_agreement hN.1.1 hA
    obtain ⟨m,h,e⟩ := binary_signed_exact N hN label valid x
    have le := h.2 A ⟨hA,ag⟩
    exact ⟨x,by omega⟩
  rintro ⟨x,hx⟩
  obtain ⟨m,⟨⟨A,⟨hA,_⟩,eq⟩,_⟩,e⟩ := binary_signed_exact N hN label valid x
  exact ⟨A,hA,by omega⟩

end SignedParsimony
