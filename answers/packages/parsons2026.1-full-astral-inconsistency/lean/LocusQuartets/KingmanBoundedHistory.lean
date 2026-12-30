module

public import LocusQuartets.KingmanBoundedDisplay

set_option autoImplicit false

@[expose] public section

namespace LocusQuartets.Kingman.Bounded

open Root
open scoped Classical

/-- After a merger, further trees can enter from populations attached
to the path to the root. The remaining operations are binary mergers. -/
inductive Continues (F : Finset Tree) : Finset Tree → Prop
  | start : Continues F F
  | arrive {G : Finset Tree} (h : Continues F G) (extra : Finset Tree) :
      Continues F (G ∪ extra)
  | merge {G : Finset Tree} {x y : Tree} (h : Continues F G) (hp : (x,y) ∈ G.offDiag) :
      Continues F (step G x y)

variable {q : Pick} {t x y : Tree} {m n : ℕ} {s u : Split} {F G : Finset Tree}

theorem Continues.preserves (h : Continues F G) (ht : t ∈ F) :
    ∃ z ∈ G, t ∈ z.nodes := by
  induction h with
  | start => exact ⟨t,ht,t.root_mem⟩
  | arrive _ _ ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    exact ⟨z, Finset.mem_union_left _ hz, hz'⟩
  | @merge H a b _ _ ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    have hc := ordered_children a b
    by_cases ha : z = a
    · subst z
      exact ⟨_, Finset.mem_insert_self _ _, Tree.node_trans hc.1 hz'⟩
    by_cases hb : z = b
    · subst z
      exact ⟨_, Finset.mem_insert_self _ _, Tree.node_trans hc.2 hz'⟩
    exact ⟨z,Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hb,Finset.mem_erase.mpr ⟨ha,hz⟩⟩),hz'⟩

theorem Continues.completed (h : Continues (step F x y) {t}) :
    orderedJoin x y ∈ t.nodes := by
  obtain ⟨z,hz,hz'⟩ := h.preserves (Finset.mem_insert_self _ _)
  rwa [Finset.mem_singleton.mp hz] at hz'

/-- Either of the true pairs fixes the quartet before the first meeting.
For a triple the fourth mark is supplied by the outgroup. -/
theorem early_forces (ht : t.On n) (h : Continues (step F x y) {t})
    (hp : below q x.mask ∪ below q y.mask = {0,1} ∨
      below q x.mask ∪ below q y.mask = {2,3}) :
    Shows q t s ↔ s = .xy := by
  have he : Shows q t .xy := by
    refine ⟨_,h.completed,?_⟩
    rw [Displays,ordered_mask,below_union]
    rcases hp with hp|hp <;> rw [hp] <;> decide
  exact ⟨fun hs => hs.unique ht he,fun hs => hs.symm ▸ he⟩

/-- When the first visible pair forms at or above the first meeting, the
payoff used in the uniform slot transition equals the final display
contrast for every continuation of this merger. -/
theorem first_pair_contrast (ht : t.On n) (h : Continues (step F x y) {t})
    (hm : m ≤ 4) (p : Pair m) (hv : p ∈ pairs m)
    (hx : below q x.mask = {p.1.castLE hm}) (hy : below q y.mask = {p.2.castLE hm}) :
    reward u p = (if Shows q t .xy then 1 else 0) - (if Shows q t u then 1 else 0) :=
  reward_eq ht h.completed hm p hv hx hy

end LocusQuartets.Kingman.Bounded
