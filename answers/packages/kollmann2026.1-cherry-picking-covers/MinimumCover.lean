import GreedyRecognition
import UniformLower

namespace CherryPickingCovers
open Finset

theorem can_singleton (H : Hierarchy) (lam:Laminar H) (A D : Taxa) (ne:D.Nonempty) :
    Can H {A} D := by
  induction n:D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases one:D.card=1
    · exact .stop one
    have po:=card_pos.mpr ne
    obtain ⟨x,y,ch⟩:=cherry_exists lam (by omega : 2≤D.card)
    have choose : ∃ x y,Eligible H {A} D x y := by
      by_cases good : x∈A → y∈A
      · refine ⟨x,y,(eligible_iff ..).mpr ⟨ch,?_⟩⟩
        intro B bm;rw [mem_singleton.mp bm];exact fun h _=>good h
      · have flip:Cherry H D y x := by
          obtain ⟨xd,yd,neq,eq⟩:=ch
          exact ⟨yd,xd,neq.symm,fun B bm bad=>eq B bm (fun q=>bad q.symm)⟩
        refine ⟨y,x,(eligible_iff ..).mpr ⟨flip,?_⟩⟩
        intro B bm;rw [mem_singleton.mp bm]
        exact fun h _=>False.elim (good (fun _=>h))
    obtain ⟨a,b,ok⟩:=choose
    have sz:=card_erase_of_mem ok.1
    exact .step ok (ih (D.erase a).card (by omega) _ ⟨b,mem_erase.mpr ⟨ok.2.2.1.symm,ok.2.1⟩⟩ rfl)

theorem cover_by_card (H : Hierarchy) (D : Taxa) (lam:Laminar H) (ne:D.Nonempty) (P : Hierarchy) :
    Cover H D P P.card := by
  induction P using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert A P fresh ih =>
    rw [card_insert_of_not_mem fresh,cover_step H D (insert A P) P.card (valid_exists H lam D ne)]
    refine ⟨{A},singleton_subset_iff.mpr (mem_insert_self ..),(can_joint ne).mp (can_singleton H lam A D ne),?_⟩
    have eq : insert A P \ {A}=P := by ext i;by_cases h:i=A <;> simp [h,fresh]
    rw [eq];exact ih

/-- A bounded, executable minimum over the ordinary sequence budgets. -/
def minimumCover (H : Hierarchy) (D : Taxa) (P : Hierarchy) : ℕ :=
  ((range (P.card+1)).filter (fun k=>greedyCover H D k P)).min.getD (P.card+1)

theorem minimum_cover_spec (H : Hierarchy) (D : Taxa) (lam:Laminar H) (ne:D.Nonempty) (P : Hierarchy) :
    IsLeast {k | Cover H D P k} (minimumCover H D P) := by
  let F:=(range (P.card+1)).filter (fun k=>greedyCover H D k P)
  have last:P.card∈F := mem_filter.mpr ⟨mem_range.mpr (by omega),
    (greedy_cover H D lam ne P.card P).mpr (cover_by_card H D lam ne P)⟩
  have nn:F.Nonempty:=⟨_,last⟩
  have value:minimumCover H D P=F.min' nn := by change F.min.getD _=_;rw [←coe_min' nn];rfl
  rw [value]
  have good := (mem_filter.mp (min'_mem F nn)).2
  refine ⟨(greedy_cover H D lam ne _ P).mp good,?_⟩
  intro k cover
  by_cases small:k≤P.card
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),(greedy_cover H D lam ne k P).mpr cover⟩)
  · exact (min'_le _ _ last).trans (by omega)

/-- Forgetting a reference clade cannot destroy a valid full reduction. -/
theorem valid_on_coarser {H K D s} (sub:K⊆H) (v:Valid H D s) : Valid K D s := by
  induction v with
  | stop one => exact .stop one
  | pick ch _ ih =>
    exact .pick ⟨ch.1,ch.2.1,ch.2.2.1,fun A am=>ch.2.2.2 _ (sub am)⟩ ih

/-- Relaxing clade constraints can only decrease the ordinary optimum.
Although runs on restrictions may change, the edge-count test is unchanged. -/
theorem minimum_coarser {H K : Hierarchy} (sub:K⊆H) (lh:Laminar H) (lk:Laminar K)
    (D : Taxa) (ne:D.Nonempty) (P : Hierarchy) : minimumCover K D P ≤ minimumCover H D P := by
  obtain ⟨S,len,valid,each⟩:=(minimum_cover_spec H D lh ne P).1
  apply (minimum_cover_spec K D lk ne P).2
  refine ⟨S,len,fun s sm=>valid_on_coarser sub (valid s sm),?_⟩
  intro A am
  obtain ⟨s,sm,run⟩:=each _ am
  have v:=valid s sm
  exact ⟨s,sm,(tight_iff (valid_on_coarser sub v) _ inter_subset_right).mp
    ((tight_iff v _ inter_subset_right).mpr run)⟩

end CherryPickingCovers
