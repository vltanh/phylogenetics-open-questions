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
  by_cases he : signal (N J) T D E r = ∅
  · simp [locate, he, candidates]
  exact heavy_bound _ (ne_empty_iff_nonempty.mp he) (N J).hits L
    (fun i _ => freq J i) _ _ (fun _ ha => (mem_filter.mp ha).2)

/-- **Theorem D** (`ext:median`). The frequent start rule reaches a minimizer given the layout and clean comparison conditions. -/
theorem median_search {I K : Type} [Fintype I] [DecidableEq K] (N : Finset K → Node I K)
    (T : I → Word) (D E r : ℕ) (X : Word)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y) (F : Finset K) (size : F.card ≤ r)
    (hf : ∀ J ⊆ F, fits (N J).U (N J).A D E r)
    (hx : ∀ J ⊆ F, Layout (N J).U (N J).A univ X (N J).Z)
    (hy : ∀ J ⊆ F, Layout (N J).U (N J).A univ (N J).Y (N J).Z)
    (ha : ∀ J ⊆ F, ∀ i, Disjoint (F \ J) ((N J).hits i) → cleanRow (N J) X (T i) r) :
    ∃ J ∈ visits (locate N T D E r) r ∅, ∀ Y, ∑ i, lev (T i) (N J).Y ≤ ∑ i, lev (T i) Y := by
  apply reach _ F _ _ size
  intro J hJ
  let n := N J
  have law := node_law n.U n.A D E r (hf J hJ)
  have px := arrange n.U n.A E X n.Z (hx J hJ)
  have py := arrange n.U n.A E n.Y n.Z (hy J hJ)
  by_cases he : signal n T D E r = ∅
  · have eq := no_signal _ _ _ _ law.1.1 px.2 T he X n.Y px.1 py.1
    left
    intro Y
    exact (sum_congr rfl (fun i _ => (eq i).symm)).trans_le (opt Y)
  have hn := ne_empty_iff_nonempty.mp he
  have bound : (F \ J).card ≤ r := (card_le_card sdiff_subset).trans size
  have free (i : I) (h : Disjoint (F \ J) (n.hits i)) :=
    clean_bound n D E r (hf J hJ) X (T i) (ha J hJ i h)
  obtain ⟨a,ha,hm⟩ := median_pivot _ _ _ _ law.1.1 px.2 T X px.1 opt _ _ r
    law.2 law.1.2 n.hits _ bound free hn
  have pos : 0 < ((signal n T D E r).filter fun i => a ∈ n.hits i).card := by
    have hp := (card_pos.mpr hn).trans_le hm
    exact (Nat.pos_of_mul_pos_left hp)
  obtain ⟨i,hi⟩ := card_pos.mp pos
  refine .inr ⟨a,mem_filter.mpr ⟨?_,hm⟩,mem_sdiff.mp ha⟩
  exact mem_biUnion.mpr ⟨i,mem_filter.mp hi⟩

end EditRadius
