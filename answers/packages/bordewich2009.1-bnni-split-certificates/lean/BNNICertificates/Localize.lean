module
public import BNNICertificates.Panel
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

namespace Ports
variable {k : ℕ} (P : Ports n k)

theorem strict (node : P.AtNode H s) (u : Admits k a) :
    P.expand a ⊂ s ∧ ∀ i ∈ «universe» k, ¬ P.expand a ⊆ P.block i := by
  have sub : P.expand a ⊆ s := by
    intro x hx
    by_contra no
    have b : x ∈ P.block 0 := node.1.symm ▸ mem_sdiff.mpr ⟨P.expand_sub u.1 hx,no⟩
    exact u.2.1 ((P.test u.1 P.zero b).mp hx)
  have ne : P.expand a ≠ s := by
    intro e
    have m : P.Fr 0 (P.expand a) := by
      rw [P.fr_iff,node.1,e]
      exact .inr (Subset.refl _)
    exact P.outer_test u P.zero m
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩,?_⟩
  intro i hi z
  have c := P.reflect u.1 (singleton_subset_iff.mpr hi) (by simpa [expand] using z)
  have le := card_le_card c
  rw [card_singleton] at le
  have := u.2.2.1
  omega

theorem absent (node : P.AtNode H s)
    (u : Admits k a) : P.expand a ∉ H := by
  intro m
  obtain ⟨lt,no⟩ := P.strict node u
  obtain ⟨b,hb,d⟩ := below_child m lt
  obtain ⟨i,hi,_,rfl⟩ := node.2.2 _ hb
  exact no _ hi d

theorem resolve (h : binary n F) (node : P.AtNode H s) (hs : s ∈ H)
    (sn : s ⊆ «universe» n) (co : ∀ a ∈ H, ∀ b ∈ F, compatible a b) : P.Refines F := by
  intro t ht
  by_cases b : t ∈ P.fringeAll F
  · exact .inr b
  have no (i) (hi : i ∈ «universe» k) : ¬ P.Fr i t :=
    fun u => b (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ht,u⟩⟩)
  have sub := (h.2.2.1 _ ht).1
  have small : t ⊂ s := by
    have ns : ¬ s ⊆ t := by
      intro e
      apply no 0 P.zero
      rw [P.fr_iff,node.1]
      right
      exact sdiff_subset_sdiff (Subset.refl _) e
    rcases co s hs t ht with st|ts|d
    · contradiction
    · exact ⟨ts,ns⟩
    have m : t ⊆ P.block 0 := by
      rw [node.1]
      exact fun _ u => mem_sdiff.mpr ⟨sub u,disjoint_right.mp d u⟩
    exact False.elim (no _ P.zero (P.fr_iff.mpr (.inl m)))
  let X := («universe» k).filter fun i => P.block i ⊆ t
  have xx : X ⊆ «universe» k := filter_subset _ _
  have zero : 0 ∉ X := fun u => (h.2.2.1 t ht).2.1 ((mem_filter.mp u).2 P.root)
  have eq : P.expand X = t := by
    ext x
    constructor
    · intro hm
      obtain ⟨i,hi,m⟩ := mem_biUnion.mp hm
      exact (mem_filter.mp hi).2 m
    intro m
    have u := sub m
    rw [← P.union] at u
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp u
    have z : i ≠ 0 := by
      intro e
      rw [e,node.1] at xi
      exact (mem_sdiff.mp xi).2 (small.1 m)
    have good : P.block i ⊆ t := by
      rcases co _ (child (node.2.1 _ hi z)).1 _ ht with u|u|u
      · exact u
      · exact False.elim (no i hi (P.fr_iff.mpr (.inl u)))
      exact False.elim (disjoint_left.mp u xi m)
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,good⟩,xi⟩
  have two : 2 ≤ X.card := by
    by_contra! low
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by have := (h.2.2.1 _ ht).2.2.1; omega)
    rw [← eq] at hx
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp hx
    have single : X = {i} := card_eq_one.mp (show X.card = 1 by have := card_pos.mpr (show X.Nonempty from ⟨_,hi⟩); omega) |>.elim
      (fun j e => by rw [e] at hi ⊢; rw [mem_singleton.mp hi])
    apply no _ (xx hi)
    rw [P.fr_iff]
    left
    simp [← eq,expand,single]
  obtain ⟨x,hx,nx⟩ := (Finset.ssubset_iff_of_subset small.1).mp small
  have src : x ∈ («universe» k).biUnion P.block := P.union.symm ▸ sn hx
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp src
  have z : i ≠ 0 := by
    intro e
    rw [e,node.1] at xi
    exact (mem_sdiff.mp xi).2 hx
  have ub : X.card ≤ k - 2 := by
    have both : ({i,0} : Side) ⊆ «universe» k \ X :=
      insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hi,fun m => nx ((mem_filter.mp m).2 xi)⟩,
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨P.zero,zero⟩)⟩
    have le := card_le_card both
    rw [card_pair z,card_sdiff_of_subset xx,«universe»,card_range] at le
    omega
  left
  exact mem_image.mpr ⟨X,P.mem_view.mpr ⟨⟨xx,zero,two,ub⟩,eq.symm ▸ ht⟩,eq⟩

end Ports
end BNNICertificates
