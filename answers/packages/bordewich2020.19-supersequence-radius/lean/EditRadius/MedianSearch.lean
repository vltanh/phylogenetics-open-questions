module

public import EditRadius.NodeWeights
public import EditRadius.Clean
public import EditRadius.Arrangement
public import EditRadius.Densities
public import EditRadius.Explore
public import EditRadius.Signal

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem locate_bound {I K : Type} [Fintype I] [DecidableEq K] (N : Finset K → Node I K)
    (T : I → Word) (D E r L : ℕ) (freq : ∀ J i, ((N J).hits i).card ≤ L) (J : Finset K) :
    (locate N T D E r J).card ≤ divisor D E r * L := by
  sorry

theorem median_search {I K : Type} [Fintype I] [DecidableEq K] (N : Finset K → Node I K)
    (T : I → Word) (D E r : ℕ) (X : Word)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y) (F : Finset K) (size : F.card ≤ r)
    (hf : ∀ J ⊆ F, fits (N J).U (N J).A D E r)
    (hx : ∀ J ⊆ F, Layout (N J).U (N J).A univ X (N J).Z)
    (hy : ∀ J ⊆ F, Layout (N J).U (N J).A univ (N J).Y (N J).Z)
    (ha : ∀ J ⊆ F, ∀ i, Disjoint (F \ J) ((N J).hits i) → cleanRow (N J) X (T i) r) :
    ∃ J ∈ visits (locate N T D E r) r ∅, ∀ Y, ∑ i, lev (T i) (N J).Y ≤ ∑ i, lev (T i) Y := by
  sorry

end EditRadius
