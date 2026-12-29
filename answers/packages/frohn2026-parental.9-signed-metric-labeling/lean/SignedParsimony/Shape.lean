module

public import SignedParsimony.Tables

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

/-- `thm:tables` -/
theorem common_tables (N : Network) (hN : SemiSimplex N) (S : Finset ℕ)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ S) :
    (∀ A, validLineage N S label A → ∃ x, rootedLabeling N S label x ∧ agreement N x A) ∧
    ∃ V : ℕ → ℕ → ℕ → ℕ, BoundaryTables N S label V ∧
      ∀ x, rootedLabeling N S label x →
        attainableMinimum (fun A => validLineage N S label A ∧ agreement N x A)
          (ppsCost N) (rootCost N x + tableCost N V x) := by
  obtain ⟨V,h⟩ := obtain_tables hN.1.1 S label valid
  exact ⟨fun _ hv => base_agreement hN.1.1 hv,V,h,fun _ hx => optimal_extension hN hx h⟩

/-- `lem:shape` -/
theorem table_shape (N : Network) (S : Finset ℕ) (label : Character)
    (V : ℕ → ℕ → ℕ → ℕ) (table : BoundaryTables N S label V)
    (h a b : ℕ) (hh : h ∈ N.reticulations) (ha : a ∈ S) (hb : b ∈ S) :
    V h a b = V h b a ∧ V h a b ≤ V h a a ∧ V h a a ≤ V h a b + 1 := by
  have reverse (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) : V h i j ≤ V h j i := by
    obtain ⟨A,hA,e⟩ := (table h hh j hj i hi).1
    rw [← e,pendantCost,pair_comm j i]
    exact (table h hh i hi j hj).2 _ hA
  refine ⟨le_antisymm (reverse a b ha hb) (reverse b a hb ha),?_,?_⟩
  · obtain ⟨A,hA,e⟩ := (table h hh a ha a ha).1
    rw [← e]
    apply le_trans ((table h hh a ha b hb).2 _ hA)
    exact Nat.add_le_add_right (card_le_card (sdiff_subset_sdiff (Subset.refl _) (by simp))) _
  obtain ⟨A,hA,e⟩ := (table h hh a ha b hb).1
  rw [← e,pendantCost,add_right_comm]
  apply le_trans ((table h hh a ha a ha).2 _ hA)
  apply Nat.add_le_add_right
  have hs : A h \ {a,a} ⊆ insert b (A h \ {a,b}) := by
    intro i
    simp
    grind
  exact (card_le_card hs).trans (card_insert_le b _)

end SignedParsimony
