module

public import PendantClustering.Defs

@[expose] public section
namespace PendantClustering
open Finset
open scoped Classical

theorem Tree.labels_mem_clades (t : Tree) : t.labels ∈ t.clades := by
  cases t <;> simp [Tree.labels, Tree.clades]

theorem Tree.clade_subset_labels {t : Tree} {C : Taxa} (h : C ∈ t.clades) : C ⊆ t.labels := by
  induction t with
  | leaf x =>
    obtain rfl := mem_singleton.mp h
    exact Subset.rfl
  | fork a b ia ib =>
    simp only [Tree.clades, mem_insert, mem_union] at h
    rcases h with h | h | h
    · subst C
      exact Subset.rfl
    · exact (ia h).trans subset_union_left
    · exact (ib h).trans subset_union_right

theorem Tree.clades_nested_or_disjoint {t : Tree} (h : t.valid)
    {A B : Taxa} (ha : A ∈ t.clades) (hb : B ∈ t.clades) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  induction t with
  | leaf x =>
    have hA : A = ({x} : Taxa) := mem_singleton.mp ha
    have hB : B = ({x} : Taxa) := mem_singleton.mp hb
    exact Or.inl (hA.trans hB.symm ▸ Subset.rfl)
  | fork a b ia ib =>
    rcases h with ⟨hvA,hvB,hd⟩
    simp only [Tree.clades,mem_insert,mem_union] at ha hb
    rcases ha with rfl | ha | ha
    · exact Or.inr (Or.inl (Tree.clade_subset_labels (t := .fork a b) (by
        simpa only [Tree.clades, mem_insert, mem_union] using hb)))
    · rcases hb with rfl | hb | hb
      · exact Or.inl (a.clade_subset_labels ha |>.trans subset_union_left)
      · exact ia hvA ha hb
      · exact Or.inr (Or.inr (hd.mono (a.clade_subset_labels ha) (b.clade_subset_labels hb)))
    · rcases hb with rfl | hb | hb
      · exact Or.inl (b.clade_subset_labels ha |>.trans subset_union_right)
      · exact Or.inr (Or.inr (hd.symm.mono (b.clade_subset_labels ha) (a.clade_subset_labels hb)))
      · exact ib hvB ha hb

theorem clades_nested_or_disjoint {X : Taxa} {H : Hierarchy} (h : Models X H)
    {A B : Taxa} (ha : A ∈ H) (hb : B ∈ H) : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  obtain ⟨t,ht,_,rfl⟩ := h
  exact t.clades_nested_or_disjoint ht ha hb

theorem clade_root_mem {X : Taxa} {H : Hierarchy} (h : Models X H) : X ∈ H := by
  obtain ⟨t,_,rfl,rfl⟩ := h
  exact t.labels_mem_clades

/-- Distinct maximal proper common subclades cannot overlap. -/
theorem atoms_disjoint {X P : Taxa} {H J : Hierarchy} (h : Models X H)
    {A B : Taxa} (ha : A ∈ atoms (common H J) P) (hb : B ∈ atoms (common H J) P)
    (hne : A ≠ B) : Disjoint A B := by
  obtain ⟨haM,_,haMax⟩ := mem_filter.mp ha
  obtain ⟨hbM,hbP,hbMax⟩ := mem_filter.mp hb
  rcases clades_nested_or_disjoint h (mem_inter.mp haM).1 (mem_inter.mp hbM).1 with hAb | hBa | hd
  · exact False.elim (haMax B hbM (Finset.ssubset_iff_subset_ne.mpr ⟨hAb,hne⟩) hbP)
  · exact False.elim (hbMax A haM (Finset.ssubset_iff_subset_ne.mpr ⟨hBa,hne.symm⟩)
      (mem_filter.mp ha).2.1)
  · exact hd

end PendantClustering
