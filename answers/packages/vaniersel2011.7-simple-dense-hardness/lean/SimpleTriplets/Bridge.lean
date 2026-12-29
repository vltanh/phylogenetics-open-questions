module

public import SimpleTriplets.Core
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets.Network
open Finset Relation

variable {N : Network} {S A B X U : Taxa} {x y : ℕ}

private theorem small_leaves (L : N.legal X) (hn : 3 ≤ X.card)
    (le : A ⊆ X.image N.leaf) (one : A.card ≤ 1) : (N.rim A).card ≤ 1 := by
  by_cases empty : A = ∅
  · have h : N.rim A = ∅ := by ext; simp [empty,rim,crosses]
    simp [h]
  obtain ⟨u,hu⟩ := ne_empty_iff_nonempty.mp empty
  have eq := eq_singleton_iff_unique_mem.mpr (And.intro hu (fun a ha =>
    card_le_one_iff.mp one ha hu))
  have uV := L.2.2.1 (le hu)
  have nr : u ≠ N.root := by
    intro h
    subst u
    have root := L.2.2.2.2.2.2 N.root L.2.1
    simp only [ite_true] at root
    have := root.2.mp (le hu)
    omega
  rw [eq,degrees L hn uV,ite_eq_right nr,ite_eq_left (le hu)]

theorem lower_population (L : N.legal X) (hn : 3 ≤ X.card) (hr : Reduced N)
    (sub : S ⊆ N.vertices) (wholeS : N.whole S) (rimS : (N.rim S).card ≤ 1)
    (h : x ∈ S) (nr : x ≠ N.root) (nl : x ∉ X.image N.leaf) :
    2 ≤ (N.below X S).card := by
  by_contra lt
  let A := S ∩ X.image N.leaf
  let B := S \ A
  have aS : A ⊆ S := inter_subset_left
  have leaf : A ⊆ X.image N.leaf := inter_subset_right
  have cover : A ⊆ (N.below X S).image N.leaf := by
    intro y hy
    obtain ⟨t,ht,ety⟩ := mem_image.mp (leaf hy)
    subst y
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,aS hy⟩,rfl⟩
  have low := small_leaves L hn leaf ((card_le_card cover).trans
    (card_image_le.trans (show (N.below X S).card ≤ 1 by omega)))
  have ab : Disjoint A B := disjoint_sdiff_self_right
  have eq : A ∪ B = S := union_sdiff_of_subset aS
  have subrim : N.between A B ⊆ N.rim A := by
    intro e he
    obtain ⟨arc,h|h⟩ := mem_filter.mp he
    · exact mem_filter.mpr ⟨arc,Or.inl ⟨h.1,disjoint_right.mp ab h.2⟩⟩
    · exact mem_filter.mpr ⟨arc,Or.inr ⟨h.1,disjoint_right.mp ab h.2⟩⟩
  have bw := (whole_split (eq.symm ▸ wholeS : N.whole (A ∪ B)) ab
    ((card_le_card subrim).trans low)).2
  have bd : Disjoint B (X.image N.leaf) := by
    rw [disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(mem_sdiff.mp hv).1,hv'⟩)
  have xb : x ∈ B := mem_sdiff.mpr ⟨h,fun a => nl (leaf a)⟩
  apply no_internal_side L hn hr B
  refine ⟨sdiff_subset.trans sub,bd,⟨x,xb,nr⟩,bw,?_⟩
  have sum := rim_split N ab
  rw [eq] at sum
  have := card_le_card subrim
  omega

theorem bridge_sides (L : N.legal X) {e : ℕ × ℕ}
    (h : ¬connectedOn (fun u v => (u,v) ∈ N.arcs.erase e ∨ (v,u) ∈ N.arcs.erase e)
        N.vertices) :
    ∃ A B : Taxa, N.root ∈ A ∧ B.Nonempty ∧ Disjoint A B ∧ N.vertices = A ∪ B ∧
      N.between A B ⊆ {e} := by
  obtain ⟨a,b,na,nb,ab,eq,no⟩ := separation h
  have only : N.between a b ⊆ {e} := by
    rintro ⟨x,y⟩ he
    rw [mem_singleton]
    by_contra ne
    obtain ⟨edge,h|h⟩ := mem_filter.mp he
    · exact no x h.1 y h.2 (Or.inl (mem_erase.mpr ⟨ne,edge⟩))
    · exact no y h.1 x h.2 (Or.inr (mem_erase.mpr ⟨ne,edge⟩))
  have root := L.2.1
  rw [eq,mem_union] at root
  rcases root with ra|rb
  · exact ⟨a,b,ra,nb,ab,eq,only⟩
  · exact ⟨b,a,rb,na,ab.symm,eq.trans (union_comm _ _),by rw [between_comm]; exact only⟩

theorem side_boundary (L : N.legal X) (dis : Disjoint A B) (eq : N.vertices = A ∪ B) :
    N.rim A = N.between A B := by
  ext e
  simp only [rim,between,mem_filter]
  refine and_congr_right fun edge => ?_
  obtain ⟨a,b⟩ := endpoints L edge
  rw [eq,mem_union] at a b
  have ux := fun h : e.1 ∈ B => disjoint_right.mp dis h
  have uy := fun h : e.2 ∈ B => disjoint_right.mp dis h
  unfold crosses
  tauto

theorem upper_population (L : N.legal X) (hn : 3 ≤ X.card) (hr : Reduced N)
    (sub : A ⊆ N.vertices) (wholeA : N.whole A) (rimA : (N.rim A).card ≤ 1)
    (ra : N.root ∈ A) : ∃ x ∈ X, N.leaf x ∈ A := by
  by_contra none
  have nl : Disjoint A (X.image N.leaf) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨t,ht,et⟩ := mem_image.mp h
    exact none ⟨t,ht,et.symm ▸ hx⟩
  have diff : ∃ x ∈ A, x ≠ N.root := by
    by_contra h
    simp only [not_exists,not_and,not_not] at h
    have eq := eq_singleton_iff_unique_mem.mpr ⟨ra,h⟩
    rw [eq,degrees L hn L.2.1,ite_eq_left rfl] at rimA
    omega
  exact no_internal_side L hn hr A ⟨sub,nl,diff,wholeA,by omega⟩

end SimpleTriplets.Network
