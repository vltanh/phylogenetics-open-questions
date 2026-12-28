module

public import MasnHardness.Graft

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
  [DecidableEq X] [DecidableEq Y]

variable {N : Network V α} {P : Network W β} {u v w : V} {a : α} {b : β}

open GraftVertex

variable [DecidableEq α]
variable [DecidableEq β]

lemma graft_labels (N : Network V α) (P : Network W β) :
    Labels (graft N P) = Labels N ×ˢ Labels P := by
  ext ⟨a,b⟩
  rw [labels_iff,mem_product,labels_iff (N := P)]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨ha,y,_,hy⟩ := g_mark.mp h
    exact ⟨ha,y,hy⟩
  · rintro ⟨ha,y,hy⟩
    exact ⟨inner a y,g_mark.mpr ⟨ha,y,rfl,hy⟩⟩

lemma graft_size (N : Network V α) (P : Network W β) :
    (graft N P).vertices.card ≤ N.vertices.card * (P.vertices.card+1) := by
  unfold graft gNodes
  apply (card_union_le _ _).trans
  apply (add_le_add card_image_le card_image_le).trans
  change N.vertices.card + (Labels N ×ˢ P.vertices).card ≤ _
  rw [card_product, mul_add,mul_one,add_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (labels_size N)) _

lemma graft_tree (hN : IsTree N) (hP : IsTree P) : IsTree (graft N P) := by
  intro x hx hn
  rcases g_predecessor N P x hx hn with ⟨i,hi,e,rfl⟩|⟨a,ha,j,hj,e,rfl⟩
  · exact (g_outer_in N P i).trans (hN i hi e)
  · exact (g_inner_in ha e).trans (hP j hj e)

def forked (N : Network V α) := (outgoing N.arcs N.root).card = 2

omit [DecidableEq α] in
lemma forked_unmarked (hN : forked N) : N.label N.root = none := by
  have hp : 0 < (outgoing N.arcs N.root).card := by rw [hN]; decide
  obtain ⟨⟨i,j⟩,e⟩ := card_pos.mp hp
  obtain ⟨he,h⟩ := mem_filter.mp e
  change i = N.root at h
  subst i
  exact edge_unmarked he

lemma graft_forked (hN : forked N) (P : Network W β) : forked (graft N P) := by
  have h := forked_unmarked hN
  change (outgoing (gArcs N P) (mount N P N.root)).card = 2
  rw [show mount N P N.root = outer N.root from by simp [mount,h],g_outer_out _ h]
  exact hN

lemma graft_reduced (hN : IsReduced N) (hP : IsReduced P) (hp : forked P) :
    IsReduced (graft N P) := by
  intro x hx hi
  change (incoming (gArcs N P) x).card = 1 at hi
  change (outgoing (gArcs N P) x).card ≠ 1
  cases x with
  | outer i =>
    obtain ⟨h,e⟩ := g_node_outer hx
    have t : mount N P i = outer i := by simp [mount,e]
    rw [← t,g_outer_in] at hi
    rw [g_outer_out _ e]
    exact hN _ h hi
  | inner a j =>
    obtain ⟨ha,h⟩ := g_node_inner hx
    rw [g_inner_out P ha]
    by_cases t : j = P.root
    · subst j
      rw [hp]
      decide
    · rw [g_inner_in ha t] at hi
      exact hP _ h hi

end
end MasnHardnessChallenge
