module

public import SupportCycleSearch.Defs

public section

namespace SupportCycleSearch

theorem fits_iff_forbids_connected_sets (T S : Finset Arc) (k : Nat) :
    Fits T S k ↔ ¬ ∃ C ⊆ S, C.card = k + 1 ∧ ChordConnected T C := by
  sorry

theorem fits_one_iff_pairwise_disjoint (T S : Finset Arc) :
    Fits T S 1 ↔ ∀ e ∈ S, ∀ f ∈ S, ¬ Overlap T e f := by
  sorry

theorem level_mono_under_arc_deletion (vertices : Finset Nat) (A B : Finset Arc)
    (h : A ⊆ B) (k : Nat) : LevelAtMost vertices B k → LevelAtMost vertices A k := by
  sorry

theorem selected_deficiencies_form_support (N : Network) (T S : Finset Arc)
    (tree : Arborescence N T) (selected : SelectsDeficiencies N T S) :
    IsSupport N (T ∪ S) := by
  sorry

theorem binary_block_rank_arc_budget
    (arcs vertices rank degreeTwo degreeThree : Nat)
    (rankIdentity : arcs + 1 = vertices + rank)
    (partition : vertices = degreeTwo + degreeThree)
    (handshake : 2 * arcs = 2 * degreeTwo + 3 * degreeThree)
    (entryAndSink : 2 ≤ degreeTwo) : 3 * rank ≤ arcs + 1 := by
  sorry

end SupportCycleSearch
