module

public import SimpleTriplets.ReductionDefs
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

theorem Tree.nonempty (a : Tree) : a.labels.Nonempty := by
  induction a with
  | leaf u => exact singleton_nonempty _
  | fork a b ia _ => exact ia.mono subset_union_left

theorem Tree.clade_sub {a : Tree} {C : Taxa} (hc : C ∈ a.clades) : C ⊆ a.labels := by
  induction a with
  | leaf u => simp [Tree.clades] at hc; subst C; exact Subset.rfl
  | fork a b ia ib =>
    simp only [clades, mem_insert,mem_union] at hc
    rw [labels]
    rcases hc with rfl|h|h
    · exact Subset.rfl
    · exact (ia h).trans subset_union_left
    exact (ib h).trans subset_union_right

theorem Tree.singleton_mem (h : z ∈ a.labels) : {z} ∈ a.clades := by
  induction a with
  | leaf u => simpa [clades,labels] using h
  | fork a b ia ib =>
    rw [labels] at h
    rw [clades]
    exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp h).imp ia ib))

theorem Tree.skip (hn : z ∉ a.labels) : a.graft z d = a := by
  induction a with
  | leaf u =>
    simp only [labels,mem_singleton] at hn
    rw [graft,ite_eq_right (Ne.symm hn)]
  | fork a b ia ib =>
    simp [labels] at hn
    rw [graft,ia hn.1,ib hn.2]

theorem Tree.graft_labels (h : z ∈ a.labels) (hd : z ∈ d.labels) :
    (a.graft z d).labels = a.labels ∪ d.labels := by
  induction a with
  | leaf u =>
    simp only [labels,mem_singleton] at h
    subst u
    rw [graft,ite_eq_left rfl,labels,union_eq_right.mpr (singleton_subset_iff.mpr hd)]
  | fork a b ia ib =>
    rw [labels] at h
    rw [graft,labels,labels]
    by_cases ha : z ∈ a.labels
    · rw [ia ha]
      by_cases hb : z ∈ b.labels
      · rw [ib hb]
        ext u; simp
      rw [skip hb, union_right_comm]
    rw [skip ha,ib ((mem_union.mp h).resolve_left ha),union_assoc]

theorem Tree.graft_valid (ha : a.valid) (hd : d.valid)
    (fresh : ∀ v ∈ a.labels, v ∈ d.labels → v = z)
    (tz : z ∈ d.labels) : (a.graft z d).valid := by
  induction a with
  | leaf u =>
    rw [graft]; split
    · exact hd
    exact trivial
  | fork a b ia ib =>
    rw [valid] at ha
    rw [graft,valid]
    refine ⟨ia ha.1 (fun v hv => fresh v (mem_union_left _ hv)),
      ib ha.2.1 (fun v hv => fresh v (mem_union_right _ hv)),?_⟩
    by_cases hl : z ∈ a.labels
    · have hr := disjoint_left.mp ha.2.2 hl
      rw [graft_labels hl tz,skip hr,disjoint_union_left]
      refine ⟨ha.2.2,disjoint_right.mpr fun v hv hd' => ?_⟩
      exact hr (fresh v (mem_union_right _ hv) hd' ▸ hv)
    rw [skip hl]
    by_cases hr : z ∈ b.labels
    · rw [graft_labels hr tz,disjoint_union_right]
      refine ⟨ha.2.2,disjoint_left.mpr fun v hv hd' => ?_⟩
      exact hl (fresh v (mem_union_left _ hv) hd' ▸ hv)
    rw [skip hr]
    exact ha.2.2

theorem Tree.graft_source (hd : z ∈ d.labels) (h : C ∈ (a.graft z d).clades) :
    C ∈ d.clades ∨ (C ∈ a.clades ∧ z ∉ C) ∨
      ∃ B ∈ a.clades, z ∈ B ∧ C = B ∪ d.labels := by
  induction a with
  | leaf u =>
    by_cases huz : u = z
    · rw [graft,ite_eq_left huz] at h
      exact Or.inl h
    rw [graft,ite_eq_right huz] at h
    refine Or.inr (Or.inl ⟨h,?_⟩)
    simp [clades] at h
    simp [h,Ne.symm huz]
  | fork a b ia ib =>
    rw [graft,clades] at h
    rcases mem_insert.mp h with rfl|hc
    · by_cases tz : z ∈ (fork a b).labels
      · exact Or.inr (Or.inr ⟨_,mem_insert_self _ _,tz,by
          simpa only [graft,labels] using graft_labels tz hd⟩)
      have sg := skip (d := d) tz
      rw [graft] at sg
      rw [← labels, sg]
      exact Or.inr (Or.inl ⟨mem_insert_self _ _,tz⟩)
    rcases mem_union.mp hc with hc|hc
    · rcases ia hc with h'|⟨h',h''⟩|⟨B,h',h'',eq⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl ⟨mem_insert_of_mem (mem_union_left _ h'),h''⟩)
      exact Or.inr (Or.inr ⟨B,mem_insert_of_mem (mem_union_left _ h'),h'',eq⟩)
    rcases ib hc with h'|⟨h',h''⟩|⟨B,h',h'',eq⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨mem_insert_of_mem (mem_union_right _ h'),h''⟩)
    exact Or.inr (Or.inr ⟨B,mem_insert_of_mem (mem_union_right _ h'),h'',eq⟩)

theorem Tree.graft_project (h : C ∈ a.clades) (hx : x ∉ a.labels) (S : Taxa) (hxS : x ∉ S) :
    Trace (a.augment x z) S (C ∩ S) := by
  induction a with
  | leaf u =>
    simp [clades] at h
    subst C
    by_cases eq : u = z
    · subst u
      exact ⟨_,by simp [augment,graft,out,clades],rfl⟩
    exact ⟨_,by simp [augment,graft,eq,clades],rfl⟩
  | fork a b ia ib =>
    simp only [clades,mem_insert,mem_union] at h
    simp [labels] at hx
    rcases h with rfl|hc|hc
    · let t := fork a b
      refine ⟨(t.augment x z).labels,?_,?_⟩
      · simp only [t,augment,graft,labels,clades,mem_insert,true_or]
      change _ = t.labels ∩ S
      unfold augment
      by_cases hz : z ∈ t.labels
      · rw [graft_labels hz (by simp [out,labels])]
        ext w
        simp only [mem_inter,mem_union,out,labels,mem_singleton]
        grind
      rw [skip hz]
    · obtain ⟨D,hD,e⟩ := ia hc hx.1
      exact ⟨D,mem_insert_of_mem (mem_union_left _ hD),e⟩
    obtain ⟨D,hD,e⟩ := ib hc hx.2
    exact ⟨D,mem_insert_of_mem (mem_union_right _ hD),e⟩

end SimpleTriplets
