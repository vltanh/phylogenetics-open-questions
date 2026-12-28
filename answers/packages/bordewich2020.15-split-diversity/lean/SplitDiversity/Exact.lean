module
public import SplitDiversity.Prizes
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset

theorem exact_cover_reduction (U : Finset ℕ) (T : Finset (Finset ℕ)) (q : ℕ)
    (hq : 2 ≤ q) (size : U.card = 3*q) (triples : ∀ C ∈ T, C ⊆ U ∧ C.card = 3) :
    (∃ Y ⊆ insert ∅ T, Y.card = q ∧ ∀ u ∈ U,
      (∃ C ∈ Y, u ∈ C) ∧ (∃ C ∈ Y, u ∉ C)) ↔
    ∃ Y ⊆ T, Y.card = q ∧ Y.biUnion id = U ∧ ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → Disjoint A B := by
  constructor
  · rintro ⟨Y,sub,len,hit⟩
    have all (C) (m : C ∈ Y) : C ⊆ U ∧ C.card ≤ 3 := by
      rcases mem_insert.mp (sub m) with rfl|p
      · simp
      exact ⟨(triples _ p).1,(triples _ p).2.le⟩
    have eq : Y.biUnion id = U := by
      apply Subset.antisymm (biUnion_subset_iff_forall_subset.mpr (fun C c => (all C c).1))
      exact fun u m => mem_biUnion.mpr (hit u m).1
    have le : ∑ C ∈ Y, C.card ≤ U.card := by
      calc
        _ ≤ ∑ _ ∈ Y, 3 := sum_le_sum fun C m => (all C m).2
        _ = U.card := by simp [len,size,mul_comm]
    have ge : U.card ≤ ∑ C ∈ Y, C.card := by
      rw [←eq];exact card_biUnion_le (t:=id)
    have three : ∀ C ∈ Y, C.card = 3 :=
      (sum_eq_sum_iff_of_le (fun C m => (all C m).2)).mp (by rw [le.antisymm ge];simp [len,size,mul_comm])
    have cnt (u) (m : u ∈ U) : 1 ≤ (Y.filter (fun C => u ∈ C)).card := by
      obtain ⟨C,c,b⟩ := (hit u m).1
      exact card_pos.mpr ⟨C,mem_filter.mpr ⟨c,b⟩⟩
    have unique : ∀ u ∈ U, 1 = (Y.filter (fun C => u ∈ C)).card := by
      apply (sum_eq_sum_iff_of_le cnt).mp
      simp only [card_filter]
      rw [sum_comm (s:=U) (t:=Y)]
      have a (C) (m : C ∈ Y) : (∑ u ∈ U, if u ∈ C then 1 else 0) = C.card := by
        rw [←sum_filter]
        have b : (U.filter fun u => u ∈ C) = C := by
          ext u; exact mem_filter.trans ⟨And.right,fun e => ⟨(all C m).1 e,e⟩⟩
        simp [b]
      rw [sum_congr rfl a,le.antisymm ge];simp
    refine ⟨Y,fun C m => (mem_insert.mp (sub m)).resolve_left ?_,len,eq,?_⟩
    · intro e;have := three C m;rw [e] at this;contradiction
    intro A p B b ne
    apply disjoint_left.mpr
    intro u x y
    exact ne (card_le_one.mp (unique u ((all A p).1 x)).ge A (mem_filter.mpr ⟨p,x⟩)
      B (mem_filter.mpr ⟨b,y⟩))
  rintro ⟨Y,sub,len,eq,d⟩
  refine ⟨Y,sub.trans (subset_insert ..),len,?_⟩
  intro u m
  rw [←eq] at m
  obtain ⟨A,p,x⟩ := mem_biUnion.mp m
  obtain ⟨B,b,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({A} : Finset (Finset ℕ)).card < Y.card by rw [len,card_singleton];omega)
  exact ⟨⟨A,p,x⟩,B,b,fun y => disjoint_left.mp (d B b A p (by simpa using n)) y x⟩

end SplitDiversity
