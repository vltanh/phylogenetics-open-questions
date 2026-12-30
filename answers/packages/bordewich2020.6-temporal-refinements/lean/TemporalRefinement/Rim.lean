module

public import TemporalRefinement.Shape

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}

variable (h : Fringe m G H X q p x D r)


theorem Fringe.old_sub (h : Fringe m G H X q p x D r) : H.vertices ⊆ G.vertices := by
  rw [h.cut]
  exact subset_union_left

theorem Fringe.new_sub (h : Fringe m G H X q p x D r) : rim q D x r ⊆ G.vertices := by
  rw [h.cut]
  exact subset_union_right

namespace Fringe

include h

theorem part (hv : v ∈ G.vertices) : v ∈ H.vertices ∨ v = r ∨ v = q x ∨ ∃ d ∈ D, q d = v := by
  simpa only [h.cut,mem_union,rim,mem_insert,mem_image] using hv

theorem ne_old (hv : v ∈ H.vertices) : v ≠ r ∧ v ≠ q x ∧ ∀ d ∈ D, v ≠ q d := by
  have hn := disjoint_left.mp h.clear hv
  simp [rim] at hn
  exact ⟨hn.1,hn.2.1,fun d hd => fun he => hn.2.2 d hd he.symm⟩

theorem node : r ∈ G.vertices := h.new_sub (mem_insert_self _ _)

theorem down : q x ∈ G.vertices := h.new_sub (mem_insert_of_mem (mem_insert_self _ _))

theorem shoot (hi : i ∈ D) : q i ∈ G.vertices :=
  h.new_sub (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi)))

theorem port (hi : i ∈ D) : p i ∈ H.vertices := h.slot _ (h.inside hi)

theorem live_donor (hi : i ∈ D) : i ∈ X := (mem_erase.mp (h.inside hi)).2

theorem distinct (hi : i ∈ D) : q i ≠ q x ∧ q i ≠ r := by
  have hx : q i ≠ q x := fun he => (mem_erase.mp (h.inside hi)).1
    (h.leaf (h.live_donor hi) h.live he)
  refine ⟨hx,?_⟩
  intro he
  by_cases hh : r = q x
  · exact hx (he.trans hh)
  exact h.extra hh (mem_image.mpr ⟨_,h.live_donor hi,he⟩)

theorem eq_tag (hi : i ∈ D) (ha : a ∈ D) : p i = p a ↔ i = a :=
  ⟨fun he => h.tag (h.inside hi) (h.inside ha) he,congrArg p⟩

theorem old_edge (he : (v,w) ∈ G.arcs) (hw : w ∈ H.vertices) : (v,w) ∈ H.arcs := by
  rwa [← incoming,h.old _ hw,incoming] at he

theorem lift_edge (he : (v,w) ∈ H.arcs) : (v,w) ∈ G.arcs := by
  rwa [← incoming,h.old _ (h.stem.ends he).2,incoming]

theorem branch_count : (pre G.arcs r).card = D.card := by
  rw [h.branch,card_image_of_injOn]
  exact fun _ ha _ hb he => h.tag (h.inside ha) (h.inside hb) he

theorem low_x : (pre G.arcs (q x)).card = 1 := by
  by_cases he : r = q x
  · rw [← he,h.branch_count,h.sign.mp he]
  rw [h.last he,card_singleton]

theorem incident (he : (v,w) ∈ G.arcs) :
    (v,w) ∈ H.arcs ∨
    (∃ i ∈ D, v = p i ∧ (w = q i ∨ w = r)) ∨
    (v = r ∧ r ≠ q x ∧ w = q x) := by
  have hp := incoming.mpr he
  have ret (hw : w = r) : ∃ i ∈ D, v = p i ∧ (w = q i ∨ w = r) := by
    rw [hw,h.branch] at hp
    obtain ⟨i,hi,hh⟩ := mem_image.mp hp
    exact ⟨i,hi,hh.symm,Or.inr hw⟩
  rcases h.part (h.top.ends he).2 with hw | hw | hw | ⟨i,hi,hq⟩
  · exact Or.inl (h.old_edge he hw)
  · exact Or.inr (Or.inl (ret hw))
  · by_cases hs : r = q x
    · exact Or.inr (Or.inl (ret (hw.trans hs.symm)))
    rw [hw,h.last hs,mem_singleton] at hp
    exact Or.inr (Or.inr ⟨hp,hs,hw⟩)
  rw [← hq,h.shoots i hi,mem_singleton] at hp
  exact Or.inr (Or.inl ⟨i,hi,hp,Or.inl hq.symm⟩)

theorem same_exit (hv : v ∈ H.vertices) (hn : v ∉ D.image p) :
    post G.arcs v = post H.arcs v := by
  ext w
  rw [outgoing,outgoing]
  refine ⟨?_,fun he => h.lift_edge he⟩
  intro he
  rcases h.incident he with hh | ⟨i,hi,hv',_⟩ | ⟨hv',_⟩
  · exact hh
  · exact (hn (mem_image.mpr ⟨i,hi,hv'.symm⟩)).elim
  exact ((h.ne_old hv).1 hv').elim

theorem exits (hi : i ∈ D) : post G.arcs (p i) = {q i,r} := by
  ext w
  rw [outgoing,mem_insert,mem_singleton]
  constructor
  · intro he
    rcases h.incident he with hh | ⟨j,hj,hij,hw⟩ | ⟨hr,_⟩
    · have hu := outgoing.mpr hh
      rw [h.origin i hi] at hu
      exact (notMem_empty _ hu).elim
    · rwa [← (h.eq_tag hi hj).mp hij] at hw
    exact ((h.ne_old (h.port hi)).1 hr).elim
  rintro (rfl | rfl)
  · rw [← incoming,h.shoots i hi,mem_singleton]
  rw [← incoming,h.branch]
  exact mem_image_of_mem _ hi

theorem new_arrow (hv : v ∈ rim q D x r) (he : (v,w) ∈ G.arcs) :
    v = r ∧ r ≠ q x ∧ w = q x := by
  have hn : v ∉ H.vertices := disjoint_right.mp h.clear hv
  rcases h.incident he with hh | ⟨i,hi,hv',_⟩ | hi
  · exact (hn (h.stem.ends hh).1).elim
  · exact (hn (hv'.symm ▸ h.port hi)).elim
  exact hi

theorem end_x : post G.arcs (q x) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨he,hn,_⟩ := h.new_arrow (mem_insert_of_mem (mem_insert_self _ _)) (outgoing.mp hw)
  exact hn he.symm

theorem end_d (hi : i ∈ D) : post G.arcs (q i) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact (h.distinct hi).2 (h.new_arrow
    (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi))) (outgoing.mp hw)).1

theorem end_node (hn : r ≠ q x) : post G.arcs r = {q x} := by
  ext w
  rw [outgoing,mem_singleton]
  refine ⟨fun he => (h.new_arrow (mem_insert_self _ _) he).2.2,?_⟩
  intro he
  rw [he,← incoming,h.last hn,mem_singleton]

end Fringe

end TemporalRefinement
