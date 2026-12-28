module

public import FixedLeafSymmetry.Undo

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Erasure

abbrev Clean (n r : ℕ) := {x : Tier n r // x.rep.Simple ∧ ¬x.rep.Symmetric}

theorem clean_card (n r : ℕ) : Fintype.card (Clean n r) = rigid n r := Nat.card_eq_fintype_card.symm

abbrev Source (n r : ℕ) :=
  Σ x : Clean n (r + 1), ↥x.val.rep.chords

abbrev Target (n r : ℕ) :=
  Σ y : Tier n r, ↥(y.rep.edges ×ˢ y.rep.edges)

def link (p : Source n r) (q : Target n r) : Prop :=
  Nonempty (Net.Undo p.1.val.rep q.1.rep p.2.val.1 p.2.val.2
    q.2.val.1.1 q.2.val.1.2 q.2.val.2.1 q.2.val.2.2)

theorem link_exists (p : Source n r) : ∃ q, link p q := by
  obtain ⟨hp, ht⟩ := mem_filter.mp p.2.property
  obtain ⟨hh, hu⟩ := (Net.mem_incoming _).mp hp
  have h := le_antisymm (p.1.property.1 _ _) (show 1 ≤ _ from hh)
  obtain ⟨P, hr, _, _, _, _, ⟨d⟩⟩ := Net.undo ht hu h
  rw [p.1.val.rep_rank] at hr
  obtain ⟨e⟩ := Tier.rep_iso P (Nat.succ.inj hr)
  let c := d.rebase e
  exact ⟨⟨Tier.ofNet P (Nat.succ.inj hr), ⟨_, c.anchors⟩⟩, ⟨c⟩⟩

theorem link_unique (p p' : Source n r) (q : Target n r)
    (hp : link p q) (hp' : link p' q) : p = p' := by
  obtain ⟨x,u⟩ := p
  obtain ⟨y,v⟩ := p'
  obtain ⟨d⟩ := hp
  obtain ⟨c⟩ := hp'
  obtain ⟨e, ht, hw⟩ := d.iso c
  have he : x = y := Subtype.ext (Tier.eq_of_iso e)
  subst y
  have hr : ¬x.val.rep.Symmetric := x.property.2
  have hf (a : x.val.rep.V) : e.f a = a := by_contra fun hn => hr ⟨e, a, hn⟩
  have huv : u = v := Subtype.ext <| Prod.ext ((hf _).symm.trans ht) ((hf _).symm.trans hw)
  rw [huv]

end Erasure

open Erasure in
/-- `lem:deletion` -/
theorem Proof.delete_bound (n r : ℕ) :
    (r+1) * rigid n (r+1) ≤ (arcCount n r)^2 * total n r := by
  choose f hf using (link_exists (n := n) (r := r))
  have i : Function.Injective f := fun p q h => link_unique p q (f q) (h ▸ hf p) (hf q)
  calc
    _ = ∑ _ : Clean n (r+1), (r+1) := by simp [clean_card, mul_comm]
    _ ≤ Fintype.card (Source n r) := by
      rw [Fintype.card_sigma]
      refine sum_le_sum fun x _ => ?_
      simpa only [Fintype.card_coe, Tier.rep_rank] using Net.chord_count x.property.1
    _ ≤ Fintype.card (Target n r) := Fintype.card_le_of_injective f i
    _ ≤ ∑ _ : Tier n r, (arcCount n r)^2 := by
      rw [Fintype.card_sigma]
      refine sum_le_sum fun x _ => ?_
      have h := x.rep.edge_count.1
      rw [x.rep_rank] at h
      simpa only [Fintype.card_coe, card_product, sq] using Nat.mul_le_mul h h
    _ = _ := by simp [total_eq, mul_comm]

end
end FixedLeafSymmetry
