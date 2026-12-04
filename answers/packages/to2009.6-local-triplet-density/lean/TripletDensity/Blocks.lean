module

public import TripletDensity.Defs
import all TripletDensity.Defs

public section
namespace TripletDensity
open Relation

private theorem connectedOn_union {E : Nat → Nat → Prop} {A B : Taxa}
    (hA : connectedOn E A) (hB : connectedOn E B) (hI : (A ∩ B).Nonempty) :
    connectedOn E (A ∪ B) := by
  obtain ⟨z,hz⟩ := hI
  have hz' := Finset.mem_inter.mp hz
  have left {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
      ReflTransGen (fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ E u v) a b :=
    ReflTransGen.mono
      (r := fun u v => u ∈ A ∧ v ∈ A ∧ E u v)
      (p := fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ E u v)
      (by intro u v h; exact ⟨Finset.mem_union_left _ h.1,Finset.mem_union_left _ h.2.1,h.2.2⟩)
      a b (hA a ha b hb)
  have right {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) :
      ReflTransGen (fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ E u v) a b :=
    ReflTransGen.mono
      (r := fun u v => u ∈ B ∧ v ∈ B ∧ E u v)
      (p := fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ E u v)
      (by intro u v h; exact ⟨Finset.mem_union_right _ h.1,Finset.mem_union_right _ h.2.1,h.2.2⟩)
      a b (hB a ha b hb)
  intro a ha b hb
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact left ha hb
  · exact (left ha hz'.1).trans (right hz'.2 hb)
  · exact (right ha hz'.2).trans (left hz'.1 hb)
  · exact right ha hb

private theorem uncut_union {E : Nat → Nat → Prop} {A B : Taxa}
    (hA : uncut E A) (hB : uncut E B) (hI : 2 ≤ (A ∩ B).card) :
    uncut E (A ∪ B) := by
  have hne := Finset.card_pos.mp (by omega : 0 < (A ∩ B).card)
  refine ⟨hA.1.mono Finset.subset_union_left,connectedOn_union hA.2.1 hB.2.1 hne,?_⟩
  intro x hx
  rw [Finset.erase_union_distrib]
  have conn (C : Taxa) (hC : uncut E C) : connectedOn E (C.erase x) := by
    by_cases hm : x ∈ C
    · exact hC.2.2 x hm
    · simpa [Finset.erase_eq_of_notMem hm] using hC.2.1
  have hinter : A.erase x ∩ B.erase x = (A ∩ B).erase x := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  apply connectedOn_union (conn A hA) (conn B hB)
  rw [hinter]
  apply Finset.card_pos.mp
  by_cases hx' : x ∈ A ∩ B
  · rw [Finset.card_erase_of_mem hx']
    omega
  · rw [Finset.erase_eq_of_notMem hx']
    omega

private theorem mem_blocks {X B : Taxa} {T : Profile} :
    B ∈ blocks X T ↔ B ⊆ X ∧ uncut (cooccur T) B ∧
      ∀ C ⊆ X, B ⊆ C → uncut (cooccur T) C → B = C := by
  classical
  simp [blocks]

theorem distinct_blocks_intersection (X : Taxa) (T : Profile) (B C : Taxa)
    (hb : B ∈ blocks X T) (hc : C ∈ blocks X T) (hne : B ≠ C) :
    (B ∩ C).card ≤ 1 := by
  by_contra h
  have hI : 2 ≤ (B ∩ C).card := by omega
  obtain ⟨hbX,hbU,hbM⟩ := mem_blocks.mp hb
  obtain ⟨hcX,hcU,hcM⟩ := mem_blocks.mp hc
  have hu := uncut_union hbU hcU hI
  have huX : B ∪ C ⊆ X := Finset.union_subset hbX hcX
  exact hne ((hbM _ huX Finset.subset_union_left hu).trans
    (hcM _ huX Finset.subset_union_right hu).symm)

private theorem observed_uncut {X : Taxa} {T : Profile} {t : Triplet}
    (hw : WellFormed X T) (ht : t ∈ T) : uncut (cooccur T) t.1 := by
  have conn (C : Taxa) (hC : C ⊆ t.1) : connectedOn (cooccur T) C := by
    intro a ha b hb
    by_cases h : a = b
    · subst b
      exact .refl
    · exact .single ⟨ha,hb,h,t,ht,hC ha,hC hb⟩
  refine ⟨Finset.card_pos.mp ?_,conn t.1 (by rfl),fun x _ => conn _ (Finset.erase_subset x t.1)⟩
  rw [(hw t ht).2.1]
  decide

theorem observed_unique_block (X : Taxa) (T : Profile) (hw : WellFormed X T)
    (t : Triplet) (ht : t ∈ T) : ∃! B, B ∈ blocks X T ∧ t.1 ⊆ B := by
  classical
  let candidates := X.powerset.filter (fun C => t.1 ⊆ C ∧ uncut (cooccur T) C)
  have hex : candidates.Nonempty := ⟨t.1,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hw t ht).1,(by rfl : t.1 ⊆ t.1),observed_uncut hw ht⟩⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image candidates Finset.card hex
  obtain ⟨hBX,hTB,hBU⟩ := Finset.mem_filter.mp hB
  have hb : B ∈ blocks X T := by
    apply mem_blocks.mpr
    refine ⟨Finset.mem_powerset.mp hBX,hBU,?_⟩
    intro C hCX hBC hCU
    have hm : C ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hCX,hTB.trans hBC,hCU⟩
    exact Finset.eq_of_subset_of_card_le hBC (hmax C hm)
  refine ⟨B,⟨hb,hTB⟩,?_⟩
  intro C hC
  by_contra hne
  have hC' := distinct_blocks_intersection X T C B hC.1 hb hne
  have h := Finset.card_le_card (Finset.subset_inter hC.2 hTB)
  have hc := (hw t ht).2.1
  omega

end TripletDensity
