module

public import FixedLeafSymmetry.Peel

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Net

def pegs (G : Net n) (only : Bool) := G.doubles.filter fun _ =>
  ¬G.Symmetric ∧ (only = true → G.doubles.card ≤ 1)

def anchors (G : Net n) (only : Bool) := G.edges.filter fun p =>
  only = true → ∀ x y, G.w x y = 2 → x = p.1 ∧ y = p.2

theorem anchors_le (G : Net n) (only : Bool) : (G.anchors only).card ≤ arcCount n G.rank :=
  (card_filter_le _ _).trans G.edge_count.1

theorem unique_anchor {G : Net n} (h : ¬G.Simple) : (G.anchors true).card ≤ 1 := by
  obtain ⟨⟨x,y⟩, hd⟩ := card_pos.mp (doubles_pos h)
  have he (p) (hp : p ∈ G.anchors true) : (x,y) = p := by
    have e := (mem_filter.mp hp).2 rfl x y ((mem_doubles _).mp hd)
    exact Prod.ext e.1 e.2
  exact card_le_one.mpr fun p hp q hq => (he p hp).symm.trans (he q hq)

theorem classify (G : Net n) :
    2 ≤ 2 * (if G.Simple then 1 else 0) + 2 * (if G.Symmetric then 1 else 0) +
    (G.pegs false).card + (G.pegs true).card := by
  by_cases h : G.Simple
  · simp [h]; omega
  by_cases g : G.Symmetric
  · simp [g]; omega
  have hd := doubles_pos h
  by_cases hc : G.doubles.card ≤ 1
  · simp [pegs, h, g, hc]; omega
  simp [pegs, h, g, hc]; omega

end Net

namespace Peeling

abbrev Source (n r : ℕ) (k : Bool) :=
  Σ x : Tier n (r + 1), ↥(x.rep.pegs k)
abbrev Target (n r : ℕ) (k : Bool) :=
  Σ x : Tier n r, ↥(x.rep.anchors k)

variable {k : Bool}

def link (p : Source n r k) (q : Target n r k) : Prop :=
  Nonempty (Net.Peel p.1.rep q.1.rep p.2.val.1 p.2.val.2 q.2.val.1 q.2.val.2)

theorem link_exists (p : Source n r k) : ∃ q, link p q := by
  obtain ⟨hp, _, h₁⟩ := mem_filter.mp p.2.property
  obtain ⟨P, hr, a, b, ⟨d⟩⟩ := Net.peel ((Net.mem_doubles _).mp hp)
  rw [p.1.rep_rank] at hr
  have he := Nat.succ.inj hr
  obtain ⟨e⟩ := Tier.rep_iso P he
  let c := d.rebase e
  refine ⟨⟨Tier.ofNet P he, ⟨(e.f a, e.f b), mem_filter.mpr ⟨c.edge, fun h => c.sole (h₁ h)⟩⟩⟩,
    ⟨c⟩⟩

theorem link_unique (p p' : Source n r k) (q : Target n r k)
    (hp : link p q) (hp' : link p' q) : p = p' := by
  obtain ⟨x,u⟩ := p
  obtain ⟨y,v⟩ := p'
  obtain ⟨d⟩ := hp
  obtain ⟨c⟩ := hp'
  obtain ⟨e, ht, hw⟩ := d.iso c
  have he : x = y := Tier.eq_of_iso e
  subst y
  have hr : ¬x.rep.Symmetric := (mem_filter.mp u.property).2.1
  have hf (a : x.rep.V) : e.f a = a := by_contra fun hn => hr ⟨e, a, hn⟩
  have huv : u = v := Subtype.ext <| Prod.ext ((hf _).symm.trans ht) ((hf _).symm.trans hw)
  rw [huv]

theorem mark_bound (n r : ℕ) (k : Bool) :
    (∑ x : Tier n (r+1), (x.rep.pegs k).card) ≤ (∑ x : Tier n r, (x.rep.anchors k).card) := by
  choose f hf using (link_exists (n := n) (r := r) (k := k))
  have i : Function.Injective f := fun p q h => link_unique p q (f q) (h ▸ hf p) (hf q)
  simpa [Source, Target, Fintype.card_sigma] using Fintype.card_le_of_injective f i

end Peeling

/-- `lem:parallel` -/
theorem Proof.parallel_bound (n r : ℕ) :
    2 * total n (r + 1) ≤ 2 * simple n (r + 1) + 2 * moved n (r + 1) +
      (arcCount n r + 1) * total n r + arcCount n r * simple n r := by
  have h := sum_le_sum (s := univ) (fun x (_ : x ∈ (univ : Finset (Tier n (r+1)))) =>
    x.rep.classify)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, card_univ,
    smul_eq_mul] at h
  have a : (∑ x : Tier n r, (x.rep.anchors false).card) ≤ arcCount n r * total n r := by
    calc
      _ ≤ ∑ _ : Tier n r, arcCount n r := sum_le_sum fun x _ => by simpa using x.rep.anchors_le false
      _ = _ := by simp [total_eq, mul_comm]
  have b : (∑ x : Tier n r, (x.rep.anchors true).card) ≤
      total n r + arcCount n r * simple n r := by
    calc
      _ ≤ ∑ x : Tier n r, (1 + arcCount n r * if x.rep.Simple then 1 else 0) := by
        apply sum_le_sum
        intro x _
        by_cases hg : x.rep.Simple
        · have hb := x.rep.anchors_le true
          rw [x.rep_rank] at hb
          simp [hg]; omega
        simpa [hg] using (Net.unique_anchor hg)
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [total_eq, simple_eq]
  have ha := (Peeling.mark_bound n r false).trans a
  have hb := (Peeling.mark_bound n r true).trans b
  rw [total_eq] at ha hb
  rw [simple_eq] at hb
  simp only [total_eq, simple_eq, moved_eq]
  rw [add_mul, one_mul]
  omega

end
end FixedLeafSymmetry
