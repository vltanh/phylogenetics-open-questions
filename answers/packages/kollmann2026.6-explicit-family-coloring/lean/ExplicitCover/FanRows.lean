module

public import ExplicitCover.Brush

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Stars
open Pairs

variable {T U V : Tree} {X Y A : Finset ℕ} {x y z n u v : ℕ} {o : Orientation}

lemma lift_fan {j : ℕ} (b : u < j) (a : x ∈ (brush u n).leaves)
    (h : separate x Y (brush u n)) (s : (Y \ (brush u n).leaves).card ≤ 1) :
    separate x Y (blocks n j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have small (T : Tree) (f : Disjoint (brush u n).leaves T.leaves) :
        (Y ∩ T.leaves).card ≤ 1 := by
      apply le_trans _ s
      apply card_le_card
      intro z hz
      obtain ⟨p,q⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨p,disjoint_right.mp f q⟩
    rw [blocks,separate]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|c
    · exact ⟨fun _ => ⟨small _ (outside ..),h⟩,fun k => (disjoint_left.mp (outside ..) a k).elim⟩
    have f := (outside n j).mono_right (included c)
    exact ⟨fun k => (disjoint_right.mp f a k).elim,fun _ => ⟨small _ f.symm,ih c⟩⟩

lemma hub_fan (a : u < n) :
    separate (hub u) (tips n u) (blocks n n) := by
  apply lift_fan a (hit_hub.mpr rfl) (local_hub ..)
  have sub : tips n u ⊆ (brush u n).leaves := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact hit_slot.mpr ⟨rfl,mem_range.mp h⟩
  rw [sdiff_eq_empty_iff_subset.mpr sub]
  simp

lemma pin_fan (a : u < n) (b : v < n) (ne : u ≠ v) :
    separate (pin u v) {hub u,pin v u} (blocks n n) := by
  have h : hub u ∈ (brush u n).leaves := hit_hub.mpr rfl
  have m : pin v u ∉ (brush u n).leaves := fun z => ne (hit_slot.mp z).1.symm
  apply lift_fan a (hit_slot.mpr ⟨rfl,b⟩)
  · apply local_singleton
    rw [card_le_one]
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  rw [card_le_one]
  simp only [mem_sdiff,mem_insert,mem_singleton]
  grind

def Hit (n : ℕ) (o : Orientation) (x y : ℕ) :=
  Extends o ((blocks n n).profile {x,y} true)

lemma hub_row (a : u < n) :
    ∃ o, ∀ v < n, Hit n o (hub u) (pin u v) := by
  have m := included (n := n) a ((hit_hub (u := u)).mpr rfl)
  obtain ⟨o,_,w⟩ := (Proof.fan _ (blocks_wf n n) _ m _).mpr (hub_fan a)
  exact ⟨o,fun v b => w _ (mem_inter.mpr
    ⟨mem_image_of_mem (pin u) (mem_range.mpr b),included a (hit_slot.mpr ⟨rfl,b⟩)⟩)⟩

lemma pin_row (a : u < n) (b : v < n) (ne : u ≠ v) :
    ∃ o, Hit n o (hub u) (pin u v) ∧ Hit n o (pin u v) (pin v u) := by
  have m := included (n := n) a ((hit_slot (u := u) (v := v)).mpr ⟨rfl,b⟩)
  obtain ⟨o,_,w⟩ := (Proof.fan _ (blocks_wf n n) _ m _).mpr (pin_fan a b ne)
  refine ⟨o,?_,w _ (mem_inter.mpr ⟨by simp,included b (hit_slot.mpr ⟨rfl,a⟩)⟩)⟩
  unfold Hit
  rw [pair_comm]
  exact w _ (mem_inter.mpr ⟨by simp,included a (hit_hub.mpr rfl)⟩)

end Stars

end ExplicitCover
