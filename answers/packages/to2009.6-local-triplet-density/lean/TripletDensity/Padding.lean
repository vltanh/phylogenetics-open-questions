module

public import TripletDensity.Defs
import all TripletDensity.Defs

public section
namespace TripletDensity

private theorem mem_holes {X : Taxa} {T : Profile} {c : Taxa} :
    c ∈ holes X T ↔ c ⊆ X ∧ c.card = 3 ∧ c ∉ T.image Prod.fst := by
  simp [holes, Finset.mem_powersetCard, and_assoc]

private theorem pad_of_dummy {X D c : Taxa} {T : Profile}
    (hX : c ⊆ X ∪ D) (h3 : c.card = 3) (hD : (c ∩ D).Nonempty) :
    ∃ d, (c,d) ∈ pad X D T := by
  let d := (c ∩ D).max' hD
  have hd := Finset.mem_inter.mp ((c ∩ D).max'_mem hD)
  refine ⟨d, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hX,h3⟩,hd.2⟩
  · exact ⟨hd.1, fun y hy => Finset.le_max' _ y hy⟩

theorem padding_holes (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) : holes (X ∪ D) (pad X D T) = holes X T := by
  ext c
  simp only [mem_holes, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨hU,hc,hnot⟩
    have hX : c ⊆ X := by
      intro a ha
      by_contra han
      have hD : a ∈ D := (Finset.mem_union.mp (hU ha)).resolve_left han
      obtain ⟨d,hadd⟩ := pad_of_dummy (T := T) hU hc ⟨a,Finset.mem_inter.mpr ⟨ha,hD⟩⟩
      exact hnot ⟨c,d,hadd,rfl⟩
    exact ⟨hX,hc,fun ⟨s,v,hT,hsc⟩ => hnot ⟨s,v,Finset.mem_union_left _ hT,hsc⟩⟩
  · rintro ⟨hX,hc,hnot⟩
    refine ⟨hX.trans Finset.subset_union_left,hc,?_⟩
    rintro ⟨s,d,hs,rfl⟩
    rcases Finset.mem_union.mp hs with hT | hNew
    · exact hnot ⟨s,d,hT,rfl⟩
    · obtain ⟨hprod,hin,_⟩ := Finset.mem_filter.mp hNew
      exact (Finset.disjoint_left.mp hd) (hX hin) (Finset.mem_product.mp hprod).2

theorem padding_complete (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) (hn : 3 ≤ X.card) (hne : D.Nonempty) :
    ∀ a ∈ X ∪ D, ∀ b ∈ X ∪ D, a ≠ b → cooccur (pad X D T) a b := by
  intro a ha b hb hab
  have hcard : 3 ≤ (X ∪ D).card :=
    hn.trans (Finset.card_le_card Finset.subset_union_left)
  have hu : ∃ z ∈ X ∪ D, z ∉ ({a,b} : Taxa) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have hc : ({a,b} : Taxa).card = 2 := by simp [hab]
    omega
  have hthird : ∃ z ∈ X ∪ D, z ≠ a ∧ z ≠ b ∧ ({a,b,z} ∩ D : Taxa).Nonempty := by
    by_cases h : a ∈ D ∨ b ∈ D
    · obtain ⟨z,hz,hnot⟩ := hu
      have hne' : z ≠ a ∧ z ≠ b := by simpa using hnot
      refine ⟨z,hz,hne'.1,hne'.2,?_⟩
      rcases h with had | hbd
      · exact ⟨a, by simp [had]⟩
      · exact ⟨b, by simp [hbd]⟩
    · obtain ⟨z,hz⟩ := hne
      have hza : z ≠ a := fun he => h (Or.inl (he ▸ hz))
      have hzb : z ≠ b := fun he => h (Or.inr (he ▸ hz))
      exact ⟨z,Finset.mem_union_right _ hz,hza,hzb,⟨z,by simp [hz]⟩⟩
  obtain ⟨z,hz,hza,hzb,hmeet⟩ := hthird
  have hs : ({a,b,z} : Taxa) ⊆ X ∪ D := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hz
  have hc : ({a,b,z} : Taxa).card = 3 := by
    have haz := Ne.symm hza
    have hbz := Ne.symm hzb
    simp [Finset.card_insert_of_notMem, hab, haz, hbz]
  obtain ⟨d,hreq⟩ := pad_of_dummy (T := T) hs hc hmeet
  exact ⟨hab, ⟨({a,b,z},d), hreq, by simp, by simp⟩⟩


theorem padding_exact_new_resolution (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) (c : Taxa) (hU : c ⊆ X ∪ D) (hc : c.card = 3)
    (hD : (c ∩ D).Nonempty) : ∃! d, (c,d) ∈ pad X D T := by
  obtain ⟨d, hd'⟩ := pad_of_dummy (T := T) hU hc hD
  refine ⟨d, hd', ?_⟩
  have fresh : ∀ e, (c,e) ∈ pad X D T → e ∈ c ∩ D ∧ (∀ y ∈ c ∩ D, y ≤ e) := by
    intro e he
    rcases Finset.mem_union.mp he with ho | hn
    · obtain ⟨x,hx⟩ := hD
      have hp := Finset.mem_inter.mp hx
      exact ((Finset.disjoint_left.mp hd) ((hw _ ho).1 hp.1) hp.2).elim
    · obtain ⟨hp, hec, hmax⟩ := Finset.mem_filter.mp hn
      exact ⟨Finset.mem_inter.mpr ⟨hec, (Finset.mem_product.mp hp).2⟩, hmax⟩
  intro e he
  have h₁ := fresh e he
  have h₂ := fresh d hd'
  exact le_antisymm (h₂.2 e h₁.1) (h₁.2 d h₂.1)

end TripletDensity
