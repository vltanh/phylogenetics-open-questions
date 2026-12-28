module

public import CoverageSplits.Defs

@[expose] public section

set_option autoImplicit false

namespace CoverageSplits

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem supertree_valid (P : List (Source α)) (hne : P ≠ [])
    (hvalid : ∀ T ∈ P, T.Valid) :
    (supertree P).Valid ∧ (supertree P).leaves = LeafUnion P ∧
      ∀ A, A ∈ (supertree P).cuts ↔ Selected P A := by
  sorry

theorem strict_consensus_on_common_leaves (P : List (Source α)) (hne : P ≠ [])
    (hvalid : ∀ T ∈ P, T.Valid) (hcover : CompleteCoverage P) (A : Finset α) :
    A ∈ (supertree P).cuts ↔ ∀ T ∈ P, A ∈ T.cuts := by
  sorry

theorem source_order_invariant {P Q : List (Source α)} (h : P.Perm Q) :
    supertree P = supertree Q := by
  sorry

theorem taxon_equivariant (e : α ≃ β) (P : List (Source α)) :
    supertree (P.map (Source.rename e)) = (supertree P).rename e := by
  sorry

theorem large_patchy_family (r m : ℕ) (hr : 2 ≤ r) (hm : 2 ≤ m) :
    let P := (List.finRange m).map (chainSource r m)
    (∀ T ∈ P, T.Valid ∧ T.leaves.card = r + 2 ∧ T.leaves ≠ LeafUnion P) ∧
      (supertree P).leaves.card = r + 2 * m ∧
      (supertree P).cuts.card = 2 * (r + m - 1) := by
  sorry

end CoverageSplits
