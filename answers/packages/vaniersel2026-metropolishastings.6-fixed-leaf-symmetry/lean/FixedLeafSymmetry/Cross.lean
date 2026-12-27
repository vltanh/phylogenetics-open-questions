module

public import FixedLeafSymmetry.Recognize

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Net.Iso

theorem transfer {G H : Net n} (e : G.Iso H) (hs : G.Symmetric) : H.Symmetric := by
  obtain ⟨j,x,hx⟩ := hs
  refine ⟨(e.symm.trans j).trans e, e.f x, ?_⟩
  change e.f (j.f (e.f.symm (e.f x))) ≠ _
  rw [e.f.symm_apply_apply]
  exact e.f.injective.ne hx

end Net.Iso

namespace Crossed

abbrev Source (n r : ℕ) := Σ x : Erasure.Clean n r, ↥x.val.rep.trees
abbrev Target (n r : ℕ) := {x : Tier n (r+2) // x.rep.Simple ∧ x.rep.Symmetric}

def link (p : Source n r) (y : Target n r) : Prop :=
  ∃ a : p.1.val.rep.Bud, a.t = p.2.val ∧ Nonempty (a.expand.Iso y.val.rep)

theorem link_exists (p : Source n r) : ∃ y, link p y := by
  obtain ⟨a, ha⟩ := Net.Bud.exists_of_tree p.1.property.1 p.2.property
  have hr : a.expand.rank = r+2 := by rw [a.rank, p.1.val.rep_rank]
  obtain ⟨e⟩ := Tier.rep_iso a.expand hr
  exact ⟨⟨Tier.ofNet a.expand hr, e.simple_iff.mp (a.simple p.1.property.1),
    e.transfer a.symm⟩, a, ha, ⟨e⟩⟩

theorem link_unique (p p' : Source n r) (y : Target n r)
    (hp : link p y) (hp' : link p' y) : p = p' := by
  obtain ⟨x,u⟩ := p
  obtain ⟨z,v⟩ := p'
  obtain ⟨a,ha,⟨d⟩⟩ := hp
  obtain ⟨b,hb,⟨c⟩⟩ := hp'
  let e := d.trans c.symm
  obtain ⟨j, ht, _⟩ := Net.Bud.reconstruct e (Net.Bud.recognized e z.property.2)
  have hz : x = z := Subtype.ext (Tier.eq_of_iso j)
  subst z
  have hr : ¬x.val.rep.Symmetric := x.property.2
  have hf : j.f a.t = a.t := by_contra fun hn => hr ⟨j, a.t, hn⟩
  have huv : u = v := Subtype.ext (ha.symm.trans (hf.symm.trans (ht.trans hb)))
  rw [huv]

end Crossed

open Crossed in
/-- `lem:cross` -/
theorem Proof.crossed_bound (n r : ℕ) :
    treeCount n r * rigid n r ≤ symmetric n (r+2) := by
  choose f hf using (link_exists (n := n) (r := r))
  have i : Function.Injective f := fun p q h => link_unique p q (f q) (h ▸ hf p) (hf q)
  have ht : Fintype.card (Target n r) = symmetric n (r+2) := Nat.card_eq_fintype_card.symm
  calc
    _ = Fintype.card (Source n r) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe, Net.count_trees, Tier.rep_rank, sum_const, card_univ,
        smul_eq_mul, Erasure.clean_card, mul_comm]
    _ ≤ Fintype.card (Target n r) := Fintype.card_le_of_injective f i
    _ = _ := ht

end
end FixedLeafSymmetry
