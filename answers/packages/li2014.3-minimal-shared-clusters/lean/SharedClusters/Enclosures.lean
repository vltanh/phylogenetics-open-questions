module

public import SharedClusters.Main
public import SharedClusters.ShellDefs

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open Relation
open scoped Classical

variable {X : Type*} {H : Finset (Finset X)} {C D U S : Finset X}

theorem reaches_hard (hC : C ∈ H) (h : accessible H C D) : D ∈ H := by
  induction h with
  | refl => exact hC
  | tail _ he _ => exact he.2.1

theorem force_inside (h : forces H C D)
    (hd : Compatible D S) (hc : C ⊆ S) : D ⊆ S := by
  rcases h.2.2 with h | h
  · exact h.trans hc
  rcases hd with hd | hd | hd
  · exact hd
  · exact False.elim (h (Or.inl (hc.trans hd)))
  · exact False.elim (h (Or.inr (Or.inr (hd.symm.mono_left hc))))

theorem unreachable (hC : C ∈ H) (hD : D ∈ H) (hn : ¬ accessible H C D) :
    Compatible C D := by
  by_contra h
  exact hn (ReflTransGen.single ⟨hC,hD,Or.inr h⟩)

variable [DecidableEq X]

theorem mem_enclosure {x : X} :
    x ∈ enclosure H C ↔ ∃ D ∈ H, accessible H C D ∧ x ∈ D := by
  simp only [enclosure,blockUnion,mem_biUnion,mem_filter,id_eq]
  exact ⟨fun ⟨D,⟨hd,h⟩,hx⟩ => ⟨D,hd,h,hx⟩,fun ⟨D,hd,h,hx⟩ => ⟨D,⟨hd,h⟩,hx⟩⟩

theorem in_enclosure (hC : C ∈ H) : C ⊆ enclosure H C := by
  exact fun _ hx => mem_enclosure.mpr ⟨C,hC,.refl,hx⟩

theorem enclosure_mono (h : accessible H C D) :
    enclosure H D ⊆ enclosure H C := by
  intro x hx
  obtain ⟨B,hb,h',hh⟩ := mem_enclosure.mp hx
  exact mem_enclosure.mpr ⟨B,hb,h.trans h',hh⟩

theorem enclosure_least (hs : Soft H S) (hc : C ⊆ S) :
    enclosure H C ⊆ S := by
  intro x hx
  obtain ⟨A,_,ha,hx⟩ := mem_enclosure.mp hx
  suffices h : A ⊆ S from h hx
  clear hx
  induction ha with
  | refl => exact hc
  | tail _ he ih =>
    exact force_inside he (compatible_symm (hs _ he.2.1)) (ih he.1)

theorem outside_enclosure (hC : C ∈ H) (hD : D ∈ H) (hn : ¬ accessible H C D) :
    enclosure H C ⊆ D ∨ Disjoint (enclosure H C) D := by
  have hn' {A} (h : accessible H C A) : Compatible A D :=
    unreachable (reaches_hard hC h) hD (fun h' => hn (h.trans h'))
  rcases unreachable hC hD hn with h | h | h
  · left
    intro x hx
    obtain ⟨A,_,ha,hx⟩ := mem_enclosure.mp hx
    suffices he : A ⊆ D from he hx
    clear hx
    induction ha with
    | refl => exact h
    | tail h₁ e ih => exact force_inside e (hn' (h₁.tail e)) (ih e.1)
  · exact False.elim (hn (ReflTransGen.single ⟨hC,hD,Or.inl h⟩))
  · right
    rw [disjoint_left]
    intro x hx hd
    obtain ⟨A,_,ha,hx⟩ := mem_enclosure.mp hx
    suffices he : Disjoint A D from disjoint_left.mp he hx hd
    clear hx hd
    induction ha with
    | refl => exact h
    | @tail B E h₁ e ih =>
      specialize ih e.1
      rcases hn' (h₁.tail e) with he | he | he
      · rcases e.2.2 with hsub|hcross
        · exact ih.mono_left hsub
        · exact False.elim (hcross (Or.inr (Or.inr (ih.mono_right he))))
      · exact False.elim (hn ((h₁.tail e).tail ⟨e.2.1,hD,Or.inl he⟩))
      · exact he

theorem enclosure_soft (hC : C ∈ H) : Soft H (enclosure H C) := by
  intro D hD
  by_cases h : accessible H C D
  · exact Or.inr (Or.inl ((in_enclosure hD).trans (enclosure_mono h)))
  · exact (outside_enclosure hC hD h).imp_right Or.inr

theorem enclosure_strong (hC : C ∈ H) : Strong H (enclosure H C) := by
  refine ⟨enclosure_soft hC, fun S hs => ?_⟩
  rcases hs C hC with h | h | h
  · exact Or.inr (Or.inl (h.trans (in_enclosure hC)))
  · exact Or.inl (enclosure_least hs h)
  by_cases he : S ⊆ enclosure H C
  · exact Or.inr (Or.inl he)
  · have hd := soft_sdiff_of_outside (enclosure_soft hC) hs
      (nonempty_sdiff_of_not_subset he)
    have hsub : C ⊆ enclosure H C \ S := fun x hx =>
      mem_sdiff.mpr ⟨in_enclosure hC hx,fun hx' => disjoint_left.mp h hx' hx⟩
    exact Or.inr (Or.inr (disjoint_left.mpr fun _ hx =>
      (mem_sdiff.mp (enclosure_least hd hsub hx)).2))

theorem soft_iff_enclosure (hC : C ∈ H) : Soft H C ↔ enclosure H C = C := by
  constructor
  · intro h
    exact subset_antisymm (enclosure_least h subset_rfl) (in_enclosure hC)
  · intro h
    exact h ▸ enclosure_soft hC

theorem mem_band :
    C ∈ band H U ↔ C ∈ H ∧ enclosure H C = U ∧ C ⊂ U := by
  exact mem_filter

theorem band_iff (hC : C ∈ H) : C ∈ band H (enclosure H C) ↔ ¬ Soft H C := by
  rw [mem_band,ssubset_iff_subset_ne,soft_iff_enclosure hC]
  simp [hC,in_enclosure hC,ne_comm]

theorem mem_branching :
    U ∈ branching H ↔ (band H U).Nonempty := by
  constructor
  · intro h
    obtain ⟨C,hc,rfl⟩ := mem_image.mp h
    have h' := mem_filter.mp hc
    exact ⟨C,(band_iff h'.1).mpr h'.2⟩
  · rintro ⟨C,hc⟩
    obtain ⟨hC,rfl,_⟩ := mem_band.mp hc
    exact mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,(band_iff hC).mp hc⟩,rfl⟩

theorem proper_accessible (hC : C ∈ H) (hD : D ∈ H) (hn : D.Nonempty)
    (h : D ⊂ enclosure H C) : accessible H C D := by
  by_contra h'
  rcases outside_enclosure hC hD h' with hs | hd
  · exact h.2 hs
  · obtain ⟨x,hx⟩ := hn
    exact disjoint_left.mp hd (h.1 hx) hx

theorem nonempty_band_member (hc : C ∈ band H U) : C.Nonempty := by
  obtain ⟨hC,rfl,_⟩ := mem_band.mp hc
  by_contra hn
  apply (band_iff hC).mp hc
  intro D _
  exact Or.inl (fun x hx => False.elim (hn ⟨x,hx⟩))

theorem accessible_strict (hc : C ∈ band H U) (h : accessible H C D) :
    D ⊂ U := by
  obtain ⟨hC,rfl,hsub⟩ := mem_band.mp hc
  induction h with
  | refl => exact hsub
  | @tail A B h₁ e ih =>
    refine ⟨(in_enclosure e.2.1).trans (enclosure_mono (h₁.tail e)), fun he => ?_⟩
    rcases e.2.2 with h' | h'
    · exact ih.2 (he.trans h')
    · exact h' (Or.inl (ih.1.trans he))

theorem band_component (hc : C ∈ band H U) :
    D ∈ band H U ↔ accessible H C D ∧ accessible H D C := by
  obtain ⟨hC,rfl,_⟩ := mem_band.mp hc
  constructor
  · intro hd
    obtain ⟨hD,he,hs⟩ := mem_band.mp hd
    refine ⟨proper_accessible hC hD (nonempty_band_member hd) hs,?_⟩
    apply proper_accessible hD hC (nonempty_band_member hc)
    rw [he]
    exact (mem_band.mp hc).2.2
  · rintro ⟨h,h'⟩
    exact mem_band.mpr ⟨reaches_hard hC h,
      subset_antisymm (enclosure_mono h) (enclosure_mono h'),accessible_strict hc h⟩

variable [Fintype X]

theorem shell_strong (hu : U ∈ shells H) : Strong H U := by
  rcases mem_insert.mp hu with rfl | hu
  · exact ⟨fun _ _ => Or.inr (Or.inl (subset_univ _)),fun _ _ => Or.inr (Or.inl (subset_univ _))⟩
  · obtain ⟨C,hC,rfl⟩ := mem_image.mp hu
    exact enclosure_strong hC

theorem enclosure_shell (hC : C ∈ H) : enclosure H C ∈ shells H := by
  exact mem_insert_of_mem (mem_image_of_mem _ hC)

theorem branching_shell (hu : U ∈ branching H) : U ∈ shells H := by
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hu
  exact enclosure_shell (mem_filter.mp hc).1

end

end SharedClusters
