module
public import BNNICertificates.Gains
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

structure Hierarchy (n : ℕ) (H : Topology) : Prop where
  live : ∀ a ∈ H, a.Nonempty
  rest : («universe» n).erase 0 ∈ H
  inside : ∀ a ∈ H, a ⊆ («universe» n).erase 0
  sing : ∀ i ∈ («universe» n).erase 0, {i} ∈ H
  lam : ∀ a ∈ H, ∀ b ∈ H, compatible a b

theorem Admits.lies (h : Admits n s) : s ⊆ («universe» n).erase 0 :=
  fun _ m => mem_erase.mpr ⟨fun e => h.2.1 (e ▸ m),h.1 m⟩

theorem clusters_compat (h : binary n F) (k : binary n G)
    (hs : s ∈ clusters n F G) {U : Topology} (e : U = F ∨ U = G) (ht : t ∈ U) :
    compatible s t := by
  have u : binary n U := by rcases e with rfl|rfl <;> assumption
  rcases mem_insert.mp hs with eq|hs
  · subst s
    exact Or.inr (Or.inl (Admits.lies (u.2.2.1 _ ht)))
  rcases mem_union.mp hs with m|m
  · exact u.2.2.2 _ (by rcases e with rfl|rfl; exact (mem_inter.mp m).1; exact (mem_inter.mp m).2) _ ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  by_cases hi : i ∈ t
  · exact .inl (singleton_subset_iff.mpr hi)
  exact .inr (.inr (by simpa))

theorem consensus (h : binary n F) (k : binary n G) : Hierarchy n (clusters n F G) := by
  have sub (a) (ha : a ∈ clusters n F G) : a ⊆ («universe» n).erase 0 := by
    rcases mem_insert.mp ha with rfl|m
    · exact Subset.refl _
    rcases mem_union.mp m with u|u
    · exact Admits.lies (h.2.2.1 _ (mem_inter.mp u).1)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    exact singleton_subset_iff.mpr hi
  refine ⟨?_,mem_insert_self _ _,sub,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|m
    · apply card_pos.mp
      rw [card_erase_of_mem h.anchor,«universe»,card_range]
      have := h.1
      omega
    rcases mem_union.mp m with u|u
    · have z := (h.2.2.1 a (mem_inter.mp u).1).2.2.1
      exact card_pos.mp (by omega)
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact singleton_nonempty _
  · exact fun i hi => mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi))
  intro s hs t ht
  rcases mem_insert.mp ht with rfl|m
  · exact .inl (sub _ hs)
  rcases mem_union.mp m with u|u
  · exact clusters_compat h k hs (.inl rfl) (mem_inter.mp u).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  by_cases hi : i ∈ s
  · exact .inr (.inl (singleton_subset_iff.mpr hi))
  exact .inr (.inr (by simpa))

theorem child (h : a ∈ children H s) : a ∈ H ∧ a ⊂ s :=
  ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem below_child (ha : a ∈ H) (hs : a ⊂ s) :
    ∃ b ∈ children H s, a ⊆ b := by
  let D := H.filter fun b => a ⊆ b ∧ b ⊂ s
  have hm : a ∈ D := mem_filter.mpr ⟨ha,Subset.refl _,hs⟩
  obtain ⟨b,hb,top⟩ := exists_max_image D card ⟨_,hm⟩
  obtain ⟨hh,ab,bs⟩ := mem_filter.mp hb
  refine ⟨b,mem_filter.mpr ⟨hh,bs,?_⟩,ab⟩
  rintro ⟨c,hc,bc,cs⟩
  exact (card_lt_card bc).not_ge (top c (mem_filter.mpr ⟨hc,ab.trans bc.1,cs⟩))

theorem Hierarchy.apart (h : Hierarchy n H) (ha : a ∈ children H s) (hb : b ∈ children H s)
    (ne : a ≠ b) : Disjoint a b := by
  obtain ⟨aa,u⟩ := child ha
  obtain ⟨bb,v⟩ := child hb
  rcases h.lam _ aa _ bb with ab|ba|d
  · exact False.elim ((mem_filter.mp ha).2.2 ⟨b,bb,Finset.ssubset_iff_subset_ne.mpr ⟨ab,ne⟩,v⟩)
  · exact False.elim ((mem_filter.mp hb).2.2 ⟨a,aa,Finset.ssubset_iff_subset_ne.mpr ⟨ba,ne.symm⟩,u⟩)
  exact d

theorem Hierarchy.cover (h : Hierarchy n H) (hs : s ∈ H) (two : 2 ≤ s.card) (hi : i ∈ s) :
    ∃ b ∈ children H s, i ∈ b := by
  have small : ({i} : Side) ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi,?_⟩
    intro e
    rw [← e,card_singleton] at two
    omega
  obtain ⟨b,hb,m⟩ := below_child (h.sing _ (h.inside _ hs hi)) small
  exact ⟨b,hb,m (mem_singleton_self _)⟩

theorem Hierarchy.branch (h : Hierarchy n H) (hs : s ∈ H) (two : 2 ≤ s.card) :
    2 ≤ (children H s).card := by
  by_contra! low
  obtain ⟨i,hi⟩ := h.live _ hs
  obtain ⟨b,hb,_⟩ := h.cover hs two hi
  apply (child hb).2.2
  intro j hj
  obtain ⟨a,ha,z⟩ := h.cover hs two hj
  rwa [card_le_one.mp (show (children H s).card ≤ 1 by omega) _ ha _ hb] at z

end BNNICertificates
