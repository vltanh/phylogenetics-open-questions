module

public import SupportCycleSearch.Defs

set_option autoImplicit false

@[expose] public section

namespace SupportCycleSearchChallenge

open SupportCycleSearch

/-- Block rank equals the maximum size of an edge-overlap component. -/
theorem level_iff_fundamental_overlap (N : Network) (hN : AlmostBinary N)
    (T S : Finset Arc) (hT : Arborescence N T) (hS : S ⊆ N.arcs)
    (hDisjoint : Disjoint T S) (k : Nat) :
    LevelAtMost N.vertices (T ∪ S) k ↔ Fits T S k := by
  sorry

/-- Select exactly one chord from each original nonleaf made into a tree leaf. -/
theorem level_based_iff_path_choices (N : Network) (hN : AlmostBinary N) (k : Nat) :
    LevelBased N k ↔
      ∃ T S : Finset Arc, Arborescence N T ∧ SelectsDeficiencies N T S ∧ Fits T S k := by
  sorry

/-- The finite constraints rule out simultaneously selected connected sets of size k+1. -/
theorem fits_iff_forbids_connected_sets (T S : Finset Arc) (k : Nat) :
    Fits T S k ↔ ¬ ∃ C ⊆ S, C.card = k + 1 ∧ ChordConnected T C := by
  sorry

/-- At threshold one the forbidden selections are pairs, giving the 2-SAT test. -/
theorem fits_one_iff_pairwise_disjoint (T S : Finset Arc) :
    Fits T S 1 ↔ ∀ e ∈ S, ∀ f ∈ S, ¬ Overlap T e f := by
  sorry

/-- Level decision separates across the input blocks, including bridges. -/
theorem level_based_iff_local_blocks (N : Network) (hN : AlmostBinary N) (k : Nat) :
    LevelBased N k ↔ ∀ W, InputBlock N W →
      ∃ S : Finset Arc, LocalSupport N W S ∧ LevelAtMost W S k := by
  sorry

end SupportCycleSearchChallenge
