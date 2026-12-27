module

public import LevelOneCover.Tables

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool} {F : Finset (Network × Finset ℕ)}

lemma Trap.excludes (a : Trap b N T Z F) (h : N.Phylo) (m : (M,Y) ∈ F)
    (c : Current T Y U) : ¬ Joint b M U := by
  rintro ⟨S,s,r⟩
  induction S generalizing M Y U with
  | nil => exact a.avoid M Y m s.2.2 (c.done.mp r)
  | cons p S ih =>
    have d := h.residuals.mp (mem_product.mp (a.valid m)).1
    have g := h.display d
    obtain ⟨_,e⟩ := s.first
    have t := h.residuals.mpr (d.trans (g.advance_display b p))
    exact ih (a.closed _ _ m _ _ t (e.arrow g)) (c.step b p) (s.tail g) r

lemma Phylo.trapped (h : N.Phylo) (d : Current T Z U) :
    (∃ F, Trap b N T Z F) ↔ ¬Joint b N U := by
  constructor
  · rintro ⟨F,t⟩
    exact t.excludes h t.start d
  intro bad
  let F := (N.residuals ×ˢ T.leaves.powerset).filter fun a =>
    ∃ U, Current T a.2 U ∧ ¬Joint b a.1 U
  refine ⟨F,⟨?_,filter_subset _ _,?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨h.residuals.mpr h.full,
      mem_powerset.mpr d.mask⟩,U,d,bad⟩
  · intro M Y m e t
    obtain ⟨l,U,c,n⟩ := mem_filter.mp m
    exact n (((h.display (h.residuals.mp (mem_product.mp l).1)).joint_empty e).mpr
      (c.done.mpr t))
  intro M Y m p Q q a
  obtain ⟨l,U,c,n⟩ := mem_filter.mp m
  have g := h.display (h.residuals.mp (mem_product.mp l).1)
  obtain ⟨rfl,z⟩ := a.play g
  have k := c.step b p
  refine mem_filter.mpr ⟨mem_product.mpr ⟨q,mem_powerset.mpr k.mask⟩,_,k,?_⟩
  rintro ⟨S,s,t⟩
  exact n ⟨p::S,s.cons g z,t⟩


lemma Phylo.mask_cover (h : N.Phylo) :
    Cover b N ↔ ∀ A ∈ N.routings, ∀ Y ∈ N.leaves.powerset.erase ∅, Joint b N (N.readout A Y) := by
  rw [h.cover]
  simp only [← h.routed,byRouting,mem_biUnion,mem_image]
  constructor
  · exact fun f A r Y m => f _ ⟨A,r,Y,m,rfl⟩
  rintro f _ ⟨A,r,Y,m,rfl⟩
  exact f _ r _ m

lemma Phylo.as_mask (h : N.Phylo) (a : A ∈ N.routings) (m : Y ∈ N.leaves.powerset.erase ∅) :
    Current (N.readout A N.leaves) Y (N.readout A Y) ∧ (N.readout A N.leaves).leaves = N.leaves :=
  ((routing_iff h).mp a).as_mask h (mem_powerset.mp (mem_erase.mp m).2)
    (ne_empty_iff_nonempty.mp (mem_erase.mp m).1)

lemma Phylo.criterion (h : N.Phylo) : Cover b N ↔ ¬Obstructed b N := by
  rw [h.mask_cover,Obstructed]
  constructor
  · rintro f ⟨A,r,Y,m,q⟩
    exact (h.trapped (h.as_mask r m).1).mp q (f _ r _ m)
  intro f A r Y m
  by_contra no
  exact f ⟨_,r,_,m,(h.trapped (h.as_mask r m).1).mpr no⟩

lemma Current.follows (c : Current T Y U) (b : Bool) (p : Pair) :
    Current T (action (T.deck T.leaves) Y p) (advance b U p) := by
  have q : action (T.deck T.leaves) Y p = mark T Y p := by
    unfold action mark Exposed deck
    split_ifs <;> rfl
  rw [q]
  exact c.step b p

lemma Phylo.accepts (h : N.Phylo) (c : Current T Y U) {k : ℕ} (a : N.arcs.card ≤ k) :
    Network.accepts b (T.deck T.leaves) k N Y ↔ Joint b N U := by
  induction k generalizing N Y U with
  | zero =>
    have n := card_eq_zero.mp (by omega : N.arcs.card = 0)
    simp [Network.accepts,n,h.joint_empty n,c.done]
  | succ k ih =>
    rw [Network.accepts]
    split
    · rename_i e
      rw [decide_eq_true_eq,h.joint_empty e,c.done]
    rename_i ne
    simp only [decide_eq_true_eq,options_iff]
    constructor
    · rintro ⟨p,⟨_,s⟩,q⟩
      obtain ⟨I,i,t⟩ := (ih (h.play b p) (c.follows b p) (by have := s.lt h;omega)).mp q
      exact ⟨p::I,i.cons h (s.changes h),t⟩
    rintro ⟨S,r,q⟩
    cases S with
    | nil => exact (ne r.2.2).elim
    | cons p S =>
      obtain ⟨e,s⟩ := r.first
      exact ⟨_,⟨e,s⟩,(ih (h.play b p) (c.follows b p) (by have := s.lt h;omega)).mpr
        ⟨S,r.tail h,q⟩⟩

lemma Phylo.masks (h : N.Phylo) : maskTest b N ↔ Cover b N := by
  rw [maskTest,decide_eq_true_eq,h.mask_cover]
  refine forall_congr' fun A => forall_congr' fun r => forall_congr' fun Y =>
    forall_congr' fun m => ?_
  obtain ⟨u,e⟩ := h.as_mask r m
  have a := h.accepts (b := b) u le_rfl
  rw [e] at a
  rw [table_eq (e.symm.subset.trans (leaf_nodes _))]
  exact a

lemma Trap.size (a : Trap b N T Z F) :
    F.card ≤ 2 ^ (N.arcs.card + T.leaves.card) := by
  have v : N.residuals.card ≤ 2 ^ N.arcs.card := by
    unfold residuals
    exact (card_image_le.trans (card_filter_le _ _)).trans (card_powerset _).le
  refine (card_le_card a.valid).trans ?_
  rw [card_product,card_powerset,pow_add]
  exact Nat.mul_le_mul_right _ v

end
end Network
end LevelOneCover
