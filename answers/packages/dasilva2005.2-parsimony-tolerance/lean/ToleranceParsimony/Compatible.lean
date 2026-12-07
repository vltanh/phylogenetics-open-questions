module

public import ToleranceParsimony.Defs

@[expose] public section

open scoped BigOperators

namespace ToleranceParsimony

/-- Intersecting compatible sides of at most half the active arms
are nested. -/
theorem rewarding_sides_nested {α : Type*} [Fintype α] [DecidableEq α]
    (a b : Finset α) (ha : 2 * a.card ≤ Fintype.card α)
    (hb : 2 * b.card ≤ Fintype.card α) (hi : (a ∩ b).Nonempty)
    (hc : compatibleSides a b) : a ⊆ b ∨ b ⊆ a := by
  rcases hc with hd | hd | hd | hd
  · obtain ⟨x, hx⟩ := hi
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.1 hx
    exact (Finset.disjoint_left.1 hd hxa hxb).elim
  · left
    intro x hx
    by_contra h
    exact Finset.disjoint_left.1 hd hx (Finset.mem_compl.2 h)
  · right
    intro x hx
    by_contra h
    exact Finset.disjoint_left.1 hd (Finset.mem_compl.2 h) hx
  · have hfull : a ∪ b = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      by_contra h
      rw [Finset.mem_union, not_or] at h
      exact Finset.disjoint_left.1 hd (Finset.mem_compl.2 h.1) (Finset.mem_compl.2 h.2)
    have hsum := Finset.card_union_add_card_inter a b
    rw [hfull, Finset.card_univ] at hsum
    have hpos := Finset.card_pos.2 hi
    omega

/-- A compatible pending split crossed inside a rewarding side has one
of its sides entirely contained in that rewarding side. -/
theorem crossing_contains_side {α : Type*} [Fintype α] [DecidableEq α]
    (reward pending : Finset α) (hc : compatibleSides reward pending)
    (ha : (reward ∩ pending).Nonempty) (hb : (reward ∩ pendingᶜ).Nonempty) :
    pending ⊆ reward ∨ pendingᶜ ⊆ reward := by
  rcases hc with h | h | h | h
  · obtain ⟨x, hx⟩ := ha
    exact ((Finset.disjoint_left.1 h) (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2).elim
  · obtain ⟨x, hx⟩ := hb
    exact ((Finset.disjoint_left.1 h) (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2).elim
  · left
    intro x hx
    by_contra hnot
    exact Finset.disjoint_left.1 h (Finset.mem_compl.2 hnot) hx
  · right
    intro x hx
    by_contra hnot
    exact Finset.disjoint_left.1 h (Finset.mem_compl.2 hnot) hx

end ToleranceParsimony
