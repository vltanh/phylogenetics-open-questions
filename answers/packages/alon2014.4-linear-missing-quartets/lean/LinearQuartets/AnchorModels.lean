module
public import LinearQuartets.AnchorFinite

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private theorem option_getD_eq {α : Type*} (p : Option α) (d : α) (h : p ≠ none) :
    p = some (p.getD d) := by cases p <;> simp_all

/-- If all missing supports avoid one taxon, triplewise compatibility gives
a completion on six taxa. Observed nonanchored entries are also respected. -/
theorem local_six_anchor_exists (P : PartialSystem 6) (hP : ThreeCompatible P)
    (a : Fin 6) (ha : ∀ c, P c = none → a ∉ taxa c) :
    ∃ Q : System 6, TreeLike Q ∧ Extends Q P := by
  have hd : ∀ i ∈ anchorDomain a, P (cell6 i) ≠ none := by
    intro i hi hn
    apply ha (cell6 i) hn
    simpa only [cell6,taxa_order] using (mem_filter.mp hi).2
  obtain ⟨r,hr⟩ := six_anchor_extension a _ (three_fits6 P hP _ hd)
  refine ⟨ofRow6 r,ofRow6_treeLike r,?_⟩
  intro c v hv
  rw [← cell6_index c] at hv ⊢
  simp only [ofRow6_cell]
  let i := index6 c
  change sixRows r i = v
  by_cases hi : i ∈ anchorDomain a
  · rw [hr i hi]
    change (P (cell6 i)).getD 0 = v
    simp [show P (cell6 i) = some v from hv]
  · obtain ⟨hj,hk,hforce⟩ := anchorPair_valid a r i hi
    let j := (anchorPair a r i).1
    let k := (anchorPair a r i).2
    obtain ⟨W,hW,hWi,hWj,hWk⟩ := hP (cell6 i) (cell6 j) (cell6 k)
      v ((P (cell6 j)).getD 0) ((P (cell6 k)).getD 0) hv
      (option_getD_eq _ _ (hd j hj)) (option_getD_eq _ _ (hd k hk))
    obtain ⟨s,hs⟩ := treeLike6_classification W hW
    have hsj : sixRows s j = sixRows r j :=
      (hs j).symm.trans (hWj.trans (hr j hj).symm)
    have hsk : sixRows s k = sixRows r k :=
      (hs k).symm.trans (hWk.trans (hr k hk).symm)
    exact (hforce s hsj hsk).symm.trans ((hs i).symm.trans hWi)

end LinearQuartets
