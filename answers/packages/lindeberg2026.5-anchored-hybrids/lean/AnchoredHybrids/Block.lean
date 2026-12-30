module

public import AnchoredHybrids.Walk

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V]
  {g : DAG V} {a b c u v w x y z : V} {P Q : V → Prop}
variable [Fintype V]
open scoped Classical

lemma last_inside (hx : x ∈ around g a b) (hp : P x)
    (h : Walk g P x y) :
    ∃ u ∈ around g a b, P u ∧ Walk g (fun t => t ∈ around g a b ∧ P t) x u ∧
      (y = u ∨ y ≠ u ∧ ∀ z ∈ around g a b, z ≠ u → ¬ Walk g (· ≠ u) y z) := by
  induction h with
  | refl => exact ⟨x,hx,hp,.refl,.inl rfl⟩
  | @tail v w t e ih =>
    obtain ⟨u,hu,pu,tu,he | ⟨he,blocked⟩⟩ := ih
    · subst v
      by_cases hw : w ∈ around g a b
      · exact ⟨w,hw,e.2.1,ReflTransGen.tail tu
          ⟨⟨hu,pu⟩,⟨hw,e.2.1⟩,e.2.2⟩,.inl rfl⟩
      exact ⟨u,hu,pu,tu,.inr ⟨fun he => hw (he.symm ▸ hu), fun _ hz hn => border hu hw e.2.2 hz hn⟩⟩
    by_cases hw : w = u
    · exact ⟨u,hu,pu,tu,.inl hw⟩
    refine ⟨u,hu,pu,tu,.inr ⟨hw,?_⟩⟩
    intro z hz hn p
    exact blocked z hz hn (ReflTransGen.head ⟨he,hw,e.2.2⟩ p)

lemma internal_walk (hne : a ≠ b) (hx : x ∈ around g a b) (hy : y ∈ around g a b)
    (h : SingleDelete P) (hp : P x) (hq : P y) :
    Walk g (fun t => t ∈ around g a b ∧ P t) x y := by
  obtain ⟨u,_,_,k,ore⟩ := last_inside hx hp (inside hne hx hy P h hp hq)
  have he : y = u := ore.elim id (fun hb => (hb.2 y hy hb.1 .refl).elim)
  exact he.symm ▸ k

/-- `lem:block` -/
theorem common_block (g : DAG V) (a b : V) (hne : a ≠ b) (h : Together g a b) :
    Biconnected g (around g a b) := by
  have ha : a ∈ around g a b := mem_around.mpr ⟨Together.same,h⟩
  have hb : b ∈ around g a b := mem_around.mpr ⟨h.flip,Together.same⟩
  refine ⟨one_lt_card.mpr ⟨a,ha,b,hb,hne⟩,?_,?_⟩
  · intro x hx y hy
    have hp : SingleDelete (fun _ : V => True) := by intro _ _ hn; exact (hn trivial).elim
    exact Walk.relax (Q:=fun v => v ∈ around g a b)
      (internal_walk hne hx hy hp trivial trivial) (fun _ hv => hv.1)
  intro z _ x hx y hy
  obtain ⟨hxz,hx'⟩ := mem_erase.mp hx
  obtain ⟨hyz,hy'⟩ := mem_erase.mp hy
  have hp : SingleDelete (· ≠ z) := by
    intro i j hi hj
    exact (not_not.mp hi).trans (not_not.mp hj).symm
  exact Walk.relax (Q:=fun v => v ∈ (around g a b).erase z)
    (internal_walk hne hx' hy' hp hxz hyz) (fun _ hv => mem_erase.mpr ⟨hv.2,hv.1⟩)

lemma level_by_block {s : Finset V} (h : Biconnected g s) :
    (s.filter (Hybrid g)).card ≤ Level g := by
  classical
  exact le_sup (f:=fun t => (t.filter (Hybrid g)).card) (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma level_le_total (g : DAG V) : Level g ≤ HybridCount g := by
  classical
  apply Finset.sup_le
  intro t _
  exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩

end Proof

end AnchoredHybridsDraft
