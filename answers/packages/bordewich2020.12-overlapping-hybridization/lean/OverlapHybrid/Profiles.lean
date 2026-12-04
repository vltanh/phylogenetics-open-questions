module

public import OverlapHybrid.Defs
import all OverlapHybrid.Defs

public noncomputable section
namespace OverlapHybrid

theorem mem_unionLeaves (P : Profile) (x : ℕ) :
    x ∈ unionLeaves P ↔ ∃ T ∈ P, x ∈ T.leaves := by
  induction P with
  | nil => simp [unionLeaves]
  | cons T P ih =>
    change x ∈ T.leaves ∪ unionLeaves P ↔ _
    rw [Finset.mem_union, ih]
    constructor
    · rintro (hx | ⟨U,hU,hx⟩)
      · exact ⟨T,List.mem_cons_self,hx⟩
      · exact ⟨U,List.mem_cons_of_mem T hU,hx⟩
    · rintro ⟨U,hU,hx⟩
      rcases List.mem_cons.mp hU with rfl | hU
      · exact Or.inl hx
      · exact Or.inr ⟨U,hU,hx⟩

theorem mem_leafSets (P : Profile) (Y : Finset ℕ) :
    Y ∈ leafSets P ↔ ∃ T ∈ P, T.leaves=Y := by
  simp [leafSets]

theorem mem_partialLabels (P : Profile) (x : ℕ) :
    x ∈ partialLabels P ↔ x ∈ unionLeaves P ∧ ∃ T ∈ P, x ∉ T.leaves := by
  classical
  simp [partialLabels]

theorem missing_subset_partial (P : Profile) {T : InputTree} (hT : T ∈ P) :
    unionLeaves P \ T.leaves ⊆ partialLabels P := by
  intro x hx
  obtain ⟨hu,hm⟩ := Finset.mem_sdiff.mp hx
  exact (mem_partialLabels P x).mpr ⟨hu,T,hT,hm⟩

theorem mask_intersection_injective (P : Profile) :
    Set.InjOn (fun Y : Finset ℕ => Y ∩ partialLabels P) (leafSets P : Set (Finset ℕ)) := by
  intro X hX Y hY he
  obtain ⟨T,hT,rfl⟩ := (mem_leafSets P X).mp hX
  obtain ⟨U,hU,rfl⟩ := (mem_leafSets P Y).mp hY
  have forward {A B : InputTree} (hA : A ∈ P) (hB : B ∈ P)
      (hI : A.leaves ∩ partialLabels P = B.leaves ∩ partialLabels P) :
      A.leaves ⊆ B.leaves := by
    intro x hx
    by_contra hn
    have hUnion := (mem_unionLeaves P x).mpr ⟨A,hA,hx⟩
    have hp : x ∈ partialLabels P :=
      (mem_partialLabels P x).mpr ⟨hUnion,B,hB,hn⟩
    have hm : x ∈ A.leaves ∩ partialLabels P := Finset.mem_inter.mpr ⟨hx,hp⟩
    rw [hI] at hm
    exact hn (Finset.mem_inter.mp hm).1
  exact Finset.Subset.antisymm (forward hT hU he) (forward hU hT he.symm)

theorem leafset_bound {P : Profile} (h : good P) :
    (leafSets P).card ≤ 2^(partialLabels P).card ∧ anchorMissing P ≤ (partialLabels P).card := by
  classical
  constructor
  · have hu : (leafSets P).image (fun Y => Y ∩ partialLabels P) ⊆ (partialLabels P).powerset := by
      intro Y hY
      obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hY
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    have hcard := Finset.card_le_card hu
    rw [Finset.card_image_of_injOn (mask_intersection_injective P), Finset.card_powerset] at hcard
    exact hcard
  · cases P with
    | nil => exact False.elim (h.1 rfl)
    | cons T P =>
      have hT : T ∈ T :: P := List.mem_cons_self
      have hM : ((unionLeaves (T :: P)) \ T.leaves).card ∈
          (T :: P).map (fun t => ((unionLeaves (T :: P)) \ t.leaves).card) :=
        List.mem_map.mpr ⟨T,hT,rfl⟩
      exact le_trans (List.min?_getD_le_of_mem hM) (Finset.card_le_card (missing_subset_partial (T :: P) hT))

theorem mem_groupCodes (P : Profile) (Y : Finset ℕ) (C : Finset Triple) :
    C ∈ groupCodes P Y ↔ ∃ T ∈ P, T.leaves=Y ∧ relTriples T.G.arcs Y=C := by
  simp [groupCodes, and_assoc]

theorem mem_uniqueCodes (P : Profile) (Y : Finset ℕ) (C : Finset Triple) :
    (Y,C) ∈ uniqueCodes P ↔ Y ∈ leafSets P ∧ C ∈ groupCodes P Y := by
  rw [mem_leafSets, mem_groupCodes]
  simp only [uniqueCodes,List.mem_toFinset,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨T,hT,hY,hC⟩
    exact ⟨⟨T,hT,hY⟩,T,hT,hY,by simpa [hY] using hC⟩
  · rintro ⟨_,T,hT,hY,hC⟩
    exact ⟨T,hT,hY,by simpa [hY] using hC⟩

theorem total_code_bound (P : Profile) (B : ℕ)
    (hB : ∀ Y ∈ leafSets P, (groupCodes P Y).card ≤ B) :
    (uniqueCodes P).card ≤ (leafSets P).card * B := by
  classical
  have h : uniqueCodes P ⊆ (leafSets P).biUnion
      (fun Y => (groupCodes P Y).image (fun C => (Y,C))) := by
    rintro ⟨Y,C⟩ hYC
    obtain ⟨hY,hC⟩ := (mem_uniqueCodes P Y C).mp hYC
    exact Finset.mem_biUnion.mpr ⟨Y,hY,Finset.mem_image.mpr ⟨C,hC,rfl⟩⟩
  calc
    _ ≤ ((leafSets P).biUnion (fun Y => (groupCodes P Y).image fun C => (Y,C))).card :=
      Finset.card_le_card h
    _ ≤ ∑ Y ∈ leafSets P, ((groupCodes P Y).image fun C => (Y,C)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ leafSets P, B := by
      apply Finset.sum_le_sum
      intro Y hY
      exact le_trans Finset.card_image_le (hB Y hY)
    _ = _ := by simp

end OverlapHybrid
