module

public import LevelOneCover.Width

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool}

lemma Current.common (a : Current T Y U) (c : Current T Y Q) (S : List Pair)
    (e : (advanceAll b U S).arcs = ∅) :
    (advanceAll b Q S).arcs = ∅ ∧ (advanceAll b U S).root = (advanceAll b Q S).root := by
  induction S generalizing Y U Q with
  | nil =>
    rw [advance_nil] at e ⊢
    have d := c.done.mpr (a.done.mp e)
    have q := (empty_leaves e).symm.trans ((a.leaves.trans c.leaves.symm).trans (empty_leaves d))
    exact ⟨d,singleton_inj.mp q⟩
  | cons p S ih => exact ih (a.step b p) (c.step b p) e

lemma routing_bound (N : Network) :
    N.routings.card ≤ 2 ^ N.ambiguous.card := by
  unfold routings
  exact (card_filter_le _ _).trans (card_image_le.trans (card_powerset _).le)

lemma residual_bound (N : Network) :
    N.residuals.card ≤ 2 ^ N.arcs.card := by
  unfold residuals
  exact (card_image_le.trans (card_filter_le _ _)).trans (card_powerset _).le

lemma mask_bound (N : Network) :
    N.routings.card * N.residuals.card * N.leaves.powerset.card ≤
      2 ^ (N.ambiguous.card + N.arcs.card + N.leaves.card) := by
  rw [card_powerset,pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (routing_bound N) (residual_bound N))

lemma tree_bound (N : Network) :
    N.byRouting.card ≤ N.routings.card * (2 ^ N.leaves.card - 1) := by
  unfold byRouting
  refine card_biUnion_le.trans ?_
  have eq : (N.leaves.powerset.erase ∅).card = 2 ^ N.leaves.card - 1 := by
    rw [card_erase_of_mem (by simp),card_powerset]
  rw [←eq,← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun _ _ => card_image_le)

lemma Phylo.bounded (h : N.Phylo) (f : Cover b N) :
    ∃ F : Finset (List Pair), F.card ≤ N.routings.card * (2 ^ N.leaves.card - 1) ∧
      (∀ S ∈ F, Row b N S) ∧ ∀ T, N.Shows T → ∃ S ∈ F, (advanceAll b T S).arcs = ∅ ∧
        (advanceAll b N S).root = (advanceAll b T S).root := by
  have each : ∀ T ∈ N.byRouting, Aligned b N T :=
    fun _ m => h.all.mp f _ (h.routed.mp m)
  unfold Aligned at each
  choose! g p using each
  refine ⟨N.byRouting.image g,card_image_le.trans (tree_bound _),?_,?_⟩
  · intro S s
    obtain ⟨_,m,rfl⟩ := mem_image.mp s
    exact (p _ m).1
  intro T d
  obtain ⟨U,t,c⟩ := d.rep h
  have m := h.routed.mpr t
  obtain ⟨_,e,w⟩ := p U m
  have k : Current T T.leaves T := ⟨d.1,d.2.1,rfl,Subset.rfl,rfl⟩
  obtain ⟨a,z⟩ := c.common k _ e
  exact ⟨_,mem_image_of_mem g m,a,w.trans z⟩

end
end Network
end LevelOneCover
