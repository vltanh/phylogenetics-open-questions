module
public import SiteConsistency.DPChoices
@[expose] public noncomputable section
namespace SiteConsistency.DP

theorem ends_bounds {B : Finset Span} (ok : ∀ e∈B,valid e) {a b k : Nat}
    (hk : k∈ends B a b) : a≤k ∧ k<b ∧ (a,k)∈B := by
  have h := Finset.mem_filter.mp hk
  exact ⟨ok _ h.2,Finset.mem_range.mp h.1,h.2⟩

theorem child_le_skip (B : Finset Span) (w : Span → Nat) (a b : Nat) :
    optimum B w (a+1) b≤bestChild B w a b := le_max_left _ _

theorem child_le_split (B : Finset Span) (w : Span → Nat) (a b k : Nat)
    (hk : k∈ends B a b) : optimum B w a k+optimum B w (k+1) b≤bestChild B w a b := by
  exact (Finset.le_sup (f := fun j => optimum B w a j+optimum B w (j+1) b) hk).trans (le_max_right _ _)

theorem assemble_best (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (hab : a≤b) (q : Choice)
    (member : q∈choices B w a b) : assemble B a b q∈bestSets B w a b := by
  classical
  rcases q with ⟨tag,L,R⟩
  cases tag with
  | none =>
    obtain ⟨win,hL,rfl⟩ := (choice_none B w a b L R).mp member
    have left := (best_iff B w (a+1) b L).mp hL
    rw [best_iff]
    constructor
    · simpa only [assemble,Finset.union_empty] using restore_feasible (feasible_mono left.1 (by omega : a≤a+1) le_rfl)
    · simp only [assemble,Finset.union_empty]
      rw [restore_score B w a b L (skip_absent left.1),left.2,win,value B w ok pos a b hab]
  | some k =>
    obtain ⟨hk,win,hL,hR⟩ := (choice_some B w a b k L R).mp member
    have kb := ends_bounds ok hk
    have left := (best_iff B w a k L).mp hL
    have right := (best_iff B w (k+1) b R).mp hR
    rw [best_iff]
    constructor
    · exact restore_feasible (union_feasible kb.1 kb.2.1 left.1 right.1)
    · change score w (restore B a b (L∪R))=optimum B w a b
      rw [restore_score B w a b (L∪R) (split_absent kb.1 kb.2.1 left.1 right.1)]
      have hs : score w (L∪R)=score w L+score w R := Finset.sum_union (split_disjoint ok left.1 right.1)
      rw [hs,left.2,right.2,win,value B w ok pos a b hab]

theorem best_assemble (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (hab : a≤b) (H : Finset Span)
    (member : H∈bestSets B w a b) : ∃ q∈choices B w a b,assemble B a b q=H := by
  classical
  have best := (best_iff B w a b H).mp member
  let J := H.erase (a,b)
  have jfeasible : J∈feasible B a b := feasible_of_subset best.1 (Finset.erase_subset _ _)
    (fun _ he => feasible_bounds best.1 (Finset.mem_of_mem_erase he))
  have absent : (a,b)∉J := Finset.notMem_erase _ _
  have equal : restore B a b J=H := restore_erase_best B w pos a b H member
  have js : score w J=bestChild B w a b := by
    have h := best.2
    rw [← equal,restore_score B w a b J absent,value B w ok pos a b hab] at h
    omega
  rcases decompose B ok a b J jfeasible absent with skip | ⟨k,hk,L,R,left,right,same⟩
  · have upper := score_le_opt (w := w) skip
    have win : optimum B w (a+1) b=bestChild B w a b := by
      have low := child_le_skip B w a b
      omega
    refine ⟨(none,J,∅),(choice_none B w a b J ∅).mpr ⟨win,?_,rfl⟩,?_⟩
    · exact (best_iff _ _ _ _ _).mpr ⟨skip,by omega⟩
    · simpa only [assemble,Finset.union_empty] using equal
  · have disj := split_disjoint ok left right
    have sumEq : score w J=score w L+score w R := by rw [same]; exact Finset.sum_union disj
    have lbound := score_le_opt (w := w) left
    have rbound := score_le_opt (w := w) right
    have bound := child_le_split B w a b k hk
    have win : optimum B w a k+optimum B w (k+1) b=bestChild B w a b := by omega
    have ls : score w L=optimum B w a k := by omega
    have rs : score w R=optimum B w (k+1) b := by omega
    refine ⟨(some k,L,R),(choice_some B w a b k L R).mpr
      ⟨hk,win,(best_iff _ _ _ _ _).mpr ⟨left,ls⟩,(best_iff _ _ _ _ _).mpr ⟨right,rs⟩⟩,?_⟩
    change restore B a b (L∪R)=H
    rwa [← same]

end SiteConsistency.DP
