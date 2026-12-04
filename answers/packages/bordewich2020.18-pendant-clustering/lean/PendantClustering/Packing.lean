module

public import PendantClustering.Certificates
public import PendantClustering.Laminar

@[expose] public section
namespace PendantClustering
open Finset
open scoped Classical

private theorem greedy_cover {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (path : ι → Finset α)
    (pivot : ∀ U ⊆ S, U.Nonempty → ∃ q ∈ U, ∃ c ∈ path q,
      ∀ r ∈ U, c ∉ path r → Disjoint (path q) (path r)) :
    ∃ P V, P ⊆ S ∧ V ⊆ S.biUnion path ∧
      (↑P : Set ι).PairwiseDisjoint path ∧
      (∀ q ∈ S, (V ∩ path q).Nonempty) ∧ P.card = V.card := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hs : S.Nonempty
  · obtain ⟨q,hq,c,hc,hpivot⟩ := pivot S Subset.rfl hs
    let U := S.filter (fun r => c ∉ path r)
    have hUS : U ⊆ S := filter_subset _ _
    have hU : U ⊂ S := filter_ssubset.mpr ⟨q,hq,not_not.mpr hc⟩
    obtain ⟨P,V,hP,hV,hd,hh,heq⟩ := ih U hU (fun T ht => pivot T (ht.trans hUS))
    have hqP : q ∉ P := fun h => (mem_filter.mp (hP h)).2 hc
    have hcV : c ∉ V := by
      intro h
      obtain ⟨r,hr,hrc⟩ := mem_biUnion.mp (hV h)
      exact (mem_filter.mp hr).2 hrc
    refine ⟨insert q P,insert c V,insert_subset hq (hP.trans hUS),?_ ,?_ ,?_ ,?_⟩
    · exact insert_subset (mem_biUnion.mpr ⟨q,hq,hc⟩)
        (hV.trans (by
          intro a ha
          obtain ⟨r,hr,ha'⟩ := mem_biUnion.mp ha
          exact mem_biUnion.mpr ⟨r,hUS hr,ha'⟩))
    · intro u hu v hv huv
      change u ∈ insert q P at hu
      change v ∈ insert q P at hv
      rcases mem_insert.mp hu with huEq | huP
      · subst u
        rcases mem_insert.mp hv with hvEq | hvP
        · exact False.elim (huv hvEq.symm)
        · exact hpivot v (hUS (hP hvP)) (mem_filter.mp (hP hvP)).2
      · rcases mem_insert.mp hv with hvEq | hvP
        · subst v
          exact (hpivot u (hUS (hP huP)) (mem_filter.mp (hP huP)).2).symm
        · exact hd huP hvP huv
    · intro r hr
      by_cases hrc : c ∈ path r
      · exact ⟨c,mem_inter.mpr ⟨mem_insert_self _ _,hrc⟩⟩
      · obtain ⟨a,ha⟩ := hh r (mem_filter.mpr ⟨hr,hrc⟩)
        exact ⟨a,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩⟩
    · rw [card_insert_of_notMem hqP, card_insert_of_notMem hcV, heq]
  · obtain rfl : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    refine ⟨∅,∅,empty_subset _,empty_subset _,?_⟩
    simp

private theorem least_clade {X : Taxa} {H : Hierarchy} (h : Models X H)
    {Q : Taxa} (hQ : Q ⊆ X) (hn : Q.Nonempty) :
    ∃ L ∈ H, Q ⊆ L ∧ ∀ B ∈ H, Q ⊆ B → L ⊆ B := by
  obtain ⟨L,hL,hmin⟩ := exists_min_image (H.filter (fun C => Q ⊆ C)) card
    ⟨X,mem_filter.mpr ⟨clade_root_mem h,hQ⟩⟩
  obtain ⟨hLH,hLQ⟩ := mem_filter.mp hL
  refine ⟨L,hLH,hLQ,?_⟩
  intro B hB hBQ
  rcases clades_nested_or_disjoint h hLH hB with hLB | hBL | hd
  · exact hLB
  · have he := eq_of_subset_of_card_le hBL (hmin B (mem_filter.mpr ⟨hB,hBQ⟩))
    exact he ▸ Subset.rfl
  · obtain ⟨x,hx⟩ := hn
    exact False.elim (disjoint_left.mp hd (hLQ hx) (hBQ hx))

private theorem hull_of_top {X : Taxa} {H : Hierarchy} (h : Models X H) {Q L C : Taxa}
    (hLH : L ∈ H) (hLQ : Q ⊆ L) (hl : ∀ B ∈ H, Q ⊆ B → L ⊆ B)
    (hC : C ∈ H) :
    C ∈ hull H Q ↔ (C ∩ Q).Nonempty ∧ C ⊆ L := by
  constructor
  · intro hm
    obtain ⟨_,hi,habove⟩ := mem_filter.mp hm
    refine ⟨hi,?_⟩
    rcases clades_nested_or_disjoint h hC hLH with hCL | hLC | hd
    · exact hCL
    · exact habove.resolve_left (not_not.mpr (hLQ.trans hLC)) L hLH hLQ
    · obtain ⟨x,hx⟩ := hi
      exact False.elim (disjoint_left.mp hd (mem_inter.mp hx).1 (hLQ (mem_inter.mp hx).2))
  · intro ⟨hi,hc⟩
    exact mem_filter.mpr ⟨hC,hi,Or.inr (fun B hB hb => hc.trans (hl B hB hb))⟩

/-- Greedy selection of the deepest remaining triplet hull gives an
equal-cardinality packing and vertex cover. -/
theorem packing_duality (X : Taxa) (H J : Hierarchy) (h : Models X H) (_j : Models X J) :
    ∃ P V, packing X H J P ∧ hits X H J V ∧ P.card = V.card := by
  classical
  let S := X.powerset.filter (badTriple X H J)
  have hS {Q : Taxa} : Q ∈ S ↔ badTriple X H J Q :=
    ⟨fun hq => (mem_filter.mp hq).2, fun hq => mem_filter.mpr ⟨mem_powerset.mpr hq.1,hq⟩⟩
  have hPivot (U : Hierarchy) (hUS : U ⊆ S) (hU : U.Nonempty) :
      ∃ Q ∈ U, ∃ C ∈ hull H Q, ∀ R ∈ U, C ∉ hull H R → Disjoint (hull H Q) (hull H R) := by
    have caps (Q : Taxa) (hQ : Q ∈ U) :
        ∃ L ∈ H, Q ⊆ L ∧ ∀ B ∈ H, Q ⊆ B → L ⊆ B := by
      have ht := hS.mp (hUS hQ)
      exact least_clade h ht.1 (card_pos.mp (by have hn := ht.2.1; omega))
    let top := fun Q => if hQ : Q ∈ U then Classical.choose (caps Q hQ) else ∅
    have top_spec (Q : Taxa) (hQ : Q ∈ U) :
        top Q ∈ H ∧ Q ⊆ top Q ∧ ∀ B ∈ H, Q ⊆ B → top Q ⊆ B := by
      simpa only [top,dite_eq_left hQ] using Classical.choose_spec (caps Q hQ)
    obtain ⟨Q,hQ,hmin⟩ := exists_min_image U (fun Q => (top Q).card) hU
    rcases top_spec Q hQ with ⟨hqH,hqL,hqMin⟩
    have hnQ : Q.Nonempty := card_pos.mp (by have hh := (hS.mp (hUS hQ)).2.1; omega)
    have hqHull : top Q ∈ hull H Q := by
      apply (hull_of_top h hqH hqL hqMin hqH).mpr
      rw [inter_eq_right.mpr hqL]
      exact ⟨hnQ,Subset.rfl⟩
    refine ⟨Q,hQ,top Q,hqHull,?_⟩
    intro R hR hNo
    refine disjoint_left.mpr (fun {C} hCQ hCR => hNo ?_)
    rcases top_spec R hR with ⟨hrH,hrL,hrMin⟩
    have hCH := (mem_filter.mp hCQ).1
    obtain ⟨_,hCLQ⟩ := (hull_of_top h hqH hqL hqMin hCH).mp hCQ
    obtain ⟨hinter,hCLR⟩ := (hull_of_top h hrH hrL hrMin hCH).mp hCR
    have hTop : top Q ⊆ top R := by
      rcases clades_nested_or_disjoint h hqH hrH with hab | hba | hd
      · exact hab
      · exact eq_of_subset_of_card_le hba (hmin R hR) ▸ Subset.rfl
      · obtain ⟨x,hx⟩ := hinter
        have hxC := (mem_inter.mp hx).1
        exact False.elim (disjoint_left.mp hd (hCLQ hxC) (hCLR hxC))
    apply (hull_of_top h hrH hrL hrMin hqH).mpr
    exact ⟨hinter.mono (fun _ hx => mem_inter.mpr ⟨hCLQ (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩),hTop⟩
  obtain ⟨P,V,hP,hV,hDisj,hHit,hEq⟩ := greedy_cover S (hull H) hPivot
  refine ⟨P,V,⟨fun _ hx => hS.mp (hP hx),fun _ ht _ hu hne => hDisj ht hu hne⟩,⟨?_,?_⟩,hEq⟩
  · intro x hx
    obtain ⟨Q,_,hxQ⟩ := mem_biUnion.mp (hV hx)
    exact (mem_filter.mp hxQ).1
  · exact fun Q hQ => hHit Q (hS.mpr hQ)

end PendantClustering
