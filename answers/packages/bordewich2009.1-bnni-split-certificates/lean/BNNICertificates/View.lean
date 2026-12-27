module
public import BNNICertificates.Ports
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

namespace Ports
variable {k : ℕ} (P : Ports n k)

theorem compat (hs : s ⊆ «universe» k) (ht : t ⊆ «universe» k) :
    compatible (P.expand s) (P.expand t) ↔ compatible s t := by
  constructor
  · rintro (a|a|a)
    · exact .inl (P.reflect hs ht a)
    · exact .inr (.inl (P.reflect ht hs a))
    refine .inr (.inr (disjoint_left.mpr ?_))
    intro i is it
    obtain ⟨x,hx⟩ := P.live _ (hs is)
    exact disjoint_left.mp a ((P.test hs (hs is) hx).mpr is) ((P.test ht (ht it) hx).mpr it)
  rintro (a|a|a)
  · exact .inl (P.mono a)
  · exact .inr (.inl (P.mono a))
  refine .inr (.inr (disjoint_left.mpr ?_))
  intro x xs xt
  obtain ⟨i,is,hx⟩ := mem_biUnion.mp xs
  exact disjoint_left.mp a is ((P.test ht (hs is) hx).mp xt)

theorem mem_view : s ∈ P.view F ↔ Admits k s ∧ P.expand s ∈ F :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1.1,h⟩⟩

theorem view_compat (h : binary n F) (hs : s ∈ P.view F) (ht : t ∈ P.view F) :
    compatible s t := by
  obtain ⟨a,b⟩ := P.mem_view.mp hs
  obtain ⟨c,d⟩ := P.mem_view.mp ht
  exact (P.compat a.1 c.1).mp (h.2.2.2 _ b _ d)

theorem fr_iff : P.Fr i t ↔ t ⊆ P.block i ∨ «universe» n \ t ⊆ P.block i := by
  by_cases e : t ⊆ P.block i <;> simp [Fr,side,e]

theorem side_turn (h : binary n F) (hi : i ∈ «universe» k) :
    ∃ r ∈ «universe» n, ∀ t ∈ P.fringe F i, P.side i t = turn n r t := by
  have other : ∃ r ∈ «universe» n, r ∉ P.block i := by
    by_cases e : i = 0
    · subst i
      have one : 1 ∈ «universe» k := mem_range.mpr (by have := P.many; omega)
      obtain ⟨x,hx⟩ := P.live _ one
      exact ⟨x,P.part one hx,disjoint_right.mp (P.separate _ P.zero _ one Nat.zero_ne_one) hx⟩
    exact ⟨0,h.anchor,disjoint_right.mp (P.separate _ hi _ P.zero e) P.root⟩
  obtain ⟨r,hr,no⟩ := other
  refine ⟨r,hr,?_⟩
  intro t ht
  by_cases e : t ⊆ P.block i
  · simp [side,turn,e,show r ∉ t from fun z => no (e z)]
  have u := (P.fr_iff.mp (mem_filter.mp ht).2).resolve_left e
  have rt : r ∈ t := by
    by_contra z
    exact no (u (mem_sdiff.mpr ⟨hr,z⟩))
  simp [side,turn,e,rt]

theorem fringe_data (h : binary n F) (hi : i ∈ «universe» k) :
    Family (P.block i) (P.dirs F i) ∧ (P.dirs F i).card = (P.fringe F i).card ∧
      Set.InjOn (P.side i) ↑(P.fringe F i) := by
  obtain ⟨r,hr,eq⟩ := P.side_turn h hi
  have sub : P.fringe F i ⊆ F := filter_subset _ _
  have inj : Set.InjOn (P.side i) ↑(P.fringe F i) := by
    intro s hs t ht u
    exact h.inject r (sub hs) (sub ht) ((eq _ hs).symm.trans (u.trans (eq _ ht)))
  refine ⟨⟨?_,?_⟩,card_image_iff.mpr inj,inj⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    refine ⟨(mem_filter.mp ht).2,?_⟩
    rw [eq _ ht]
    exact (h.turn_size (sub ht) r).2.1
  intro s hs t ht
  have inc : P.dirs F i ⊆ crown n r F := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    rw [eq _ hv]
    exact mem_insert_of_mem (mem_image_of_mem _ (sub hv))
  exact (h.rooted hr).2 _ (inc hs) _ (inc ht)

end Ports
end BNNICertificates
