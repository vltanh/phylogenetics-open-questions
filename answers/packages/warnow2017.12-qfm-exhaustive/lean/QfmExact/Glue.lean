module

public import QfmExact.Prune

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

def expand (A B : Side) (d : ℕ) (K : Side) : Side :=
  if d ∈ K then (K ∩ A) ∪ B else K ∩ A

def Aligned (t : Tree) (A C : Side) := C ⊆ A ∨ t.taxa \ A ⊆ C

theorem side_sub (ha : A ∈ t.splits) : A ⊆ t.taxa := (Tree.bounds ha).2.1

theorem insert_sub (ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A) :
    insert d A ⊆ t.taxa := insert_subset (mem_sdiff.mp hd).1 (side_sub ha)

private theorem alignedExpand (ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A)
    (hc : C ∈ t.splits) (al : Aligned t A C) :
    expand A (t.taxa \ A) d (C ∩ insert d A) = C := by
  have hA := side_sub ha
  have hC := side_sub hc
  ext i
  unfold expand
  unfold Aligned at al
  simp only [Finset.subset_iff,mem_sdiff] at al hA hC hd
  split <;> simp only [mem_inter,mem_insert,mem_union,mem_sdiff] at * <;> grind

theorem alignedProjected (_ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A)
    (hc : C ∈ t.splits) (al : Aligned t A C) :
    C ∩ insert d A ∈ projected (insert d A) t.splits := by
  refine mem_projected.mpr ⟨⟨C,hc,rfl⟩,?_,?_⟩
  · rcases al with h|h
    · obtain ⟨i,hi⟩ := (Tree.bounds hc).1
      exact ⟨i,mem_inter.mpr ⟨hi,mem_insert_of_mem (h hi)⟩⟩
    · exact ⟨d,mem_inter.mpr ⟨h hd,mem_insert_self _ _⟩⟩
  intro eq
  have h : insert d A ⊆ C := by rw [← eq]; exact inter_subset_left
  rcases al with k|k
  · exact (mem_sdiff.mp hd).2 (k (h (mem_insert_self _ _)))
  apply (Tree.bounds hc).2.2
  intro i hi
  by_cases a : i ∈ A
  · exact h (mem_insert_of_mem a)
  exact k (mem_sdiff.mpr ⟨hi,a⟩)

theorem alignedRepresentative (ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A)
    (hk : B ∈ projected (insert d A) t.splits) :
    ∃ C ∈ t.splits, Aligned t A C ∧ C ∩ insert d A = B := by
  obtain ⟨⟨C,hc,rfl⟩,ne,ne'⟩ := mem_projected.mp hk
  have h := Tree.compat hc ha
  have hs : d ∉ A := (mem_sdiff.mp hd).2
  rcases h with a|a|a|a
  · exact ⟨C,hc,.inl a,rfl⟩
  · refine ⟨A,ha,.inl Subset.rfl,?_⟩
    have dd : d ∉ C := fun k => ne' (inter_eq_right.mpr (insert_subset k a))
    ext i
    simp only [mem_inter,mem_insert]
    have f : i ∈ A → i ∈ C := fun k => a k
    grind
  · refine ⟨_,Tree.reverse ha,.inr Subset.rfl,?_⟩
    obtain ⟨j,hj⟩ := ne
    obtain ⟨jC,jA⟩ := mem_inter.mp hj
    have e : j = d := (mem_insert.mp jA).resolve_right (mem_sdiff.mp (a jC)).2
    subst j
    ext i
    simp only [mem_inter,mem_insert]
    have f : i ∈ C → i ∈ t.taxa \ A := fun k => a k
    simp only [mem_sdiff] at f hd ⊢
    grind
  · exact ⟨C,hc,.inr a,rfl⟩

theorem lifted (ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A) :
    C ∈ lift A (t.taxa \ A) d (projected (insert d A) t.splits) ↔
      C ∈ t.splits ∧ Aligned t A C := by
  change C ∈ (projected (insert d A) t.splits).image (expand A (t.taxa \ A) d) ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨B,hb,rfl⟩
    obtain ⟨K,hk,a,rfl⟩ := alignedRepresentative ha hd hb
    rw [alignedExpand ha hd hk a]
    exact ⟨hk,a⟩
  · rintro ⟨hc,al⟩
    exact ⟨_,alignedProjected ha hd hc al,alignedExpand ha hd hc al⟩

theorem glue_projected (tree : Tree) (side : Side) (p q : ℕ) (edge : side ∈ tree.splits)
    (hp : p ∈ tree.taxa \ side) (hq : q ∈ side) :
    lift side (tree.taxa \ side) p (projected (insert p side) tree.splits) ∪
      lift (tree.taxa \ side) side q
        (projected (insert q (tree.taxa \ side)) tree.splits) = tree.splits := by
  have e := Finset.sdiff_sdiff_eq_self (side_sub edge)
  have hq' : q ∈ tree.taxa \ (tree.taxa \ side) := e.symm ▸ hq
  ext C
  have h := lifted (C := C) (Tree.reverse edge) hq'
  unfold Aligned at h
  rw [e] at h
  rw [mem_union, lifted edge hp, h]
  unfold Aligned
  constructor
  · tauto
  intro c
  have := Tree.compat c edge
  tauto

end QfmExact
