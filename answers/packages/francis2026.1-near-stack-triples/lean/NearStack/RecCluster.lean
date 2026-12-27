module

public import NearStack.Reduce
public import NearStack.RecDefs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

lemma Cl.swap (h : Cl A x y z) : Cl A y x z := by
  obtain ⟨v,hx,hy,hz⟩ := h
  exact ⟨v,hy,hx,hz⟩

lemma Pair.swap (h : Pair N x y z) : Pair N y x z := by
  obtain ⟨A,ha,h⟩ := h
  exact ⟨A,ha,h.swap⟩

lemma Pair.diff (h : Pair N x y z) : x ≠ z := by
  obtain ⟨A,_,v,hx,_,hz⟩ := h
  exact fun he => hz (he ▸ hx)

lemma Pair.triple (h : Pair N x y z) (hx : x ∈ N.leaves) (hy : y ∈ N.leaves)
    (hz : z ∈ N.leaves) (hne : x ≠ y) : N.HasTriple x y z := by
  obtain ⟨A,ha,v,px,py,pz⟩ := h
  exact ⟨hne,fun e => pz (e ▸ py),fun e => pz (e ▸ px),hx,hy,hz,A,v,ha,px,py,pz⟩

lemma of_triple (h : N.HasTriple x y z) : Pair N x y z := by
  obtain ⟨_,_,_,_,_,_,A,v,ha,hx,hy,hz⟩ := h
  exact ⟨A,ha,v,hx,hy,hz⟩

lemma Pair.echo (hN : N.Normal) (hx : x ∈ N.leaves) (hne : x ≠ z) : Pair N x x z := by
  obtain ⟨A,ha⟩ := bare_switch hN
  exact ⟨A,ha,x,.refl,.refl,fun h => hne (leaf_last hx (reach_lift ha.1 h))⟩

lemma Pair.transport (h : Pair N x y z) (hM : M.Normal) (hs : SameTriples N M)
    (he : N.leaves = M.leaves) (hx : x ∈ N.leaves) (hy : y ∈ N.leaves)
    (hz : z ∈ N.leaves) : Pair M x y z := by
  by_cases ne : x = y
  · subst y
    exact Pair.echo hM (he ▸ hx) h.diff
  exact of_triple ((hs x y z).mp (h.triple hx hy hz ne))

lemma force (hn : ¬ Pair N x y z) (ha : N.Switching A)
    (hx : R A v x) (hy : R A v y) : R A v z := by
  by_contra he
  exact hn ⟨A,ha,v,hx,hy,he⟩

lemma switched_step (hN : N.Normal) (ha : N.Switching A) (hu : u ∈ N.nodes)
    (hne : u ≠ N.root) : ∃ p, rel A p u := by
  obtain ⟨p,_,e⟩ := (switch_root hN ha hu).cases_tail.resolve_left hne
  exact ⟨p,e⟩

lemma switch_induction (hN : N.Normal) (ha : N.Switching A) (hb : N.Switching B)
    (P : Finset Arc → Prop) (init : P A)
    (step : ∀ {C D : Finset Arc} (r : ℤ), N.Switching C → N.Switching D →
      (∀ u v, v ≠ r → (rel D u v ↔ rel C u v)) → P C → P D) : P B := by
  suffices ∀ k : ℕ, ∀ C, N.Switching C → P C → (B \ C).card ≤ k → P B from
    this _ A ha init le_rfl
  intro k
  induction k with
  | zero =>
    intro C hc hp he
    have eq : C = B := by
      have hsub : B ⊆ C := sdiff_eq_empty_iff_subset.mp
        (card_eq_zero.mp (Nat.eq_zero_of_le_zero he))
      refine Subset.antisymm ?_ hsub
      rintro ⟨u,v⟩ e
      have f : rel N.arcs u v := hc.1 e
      obtain ⟨p,ep⟩ := switched_step hN hb (head_node f) (head_nonroot hN f)
      exact switch_parent hN hc (show rel C p v from hsub ep) e ▸ ep
    exact eq ▸ hp
  | succ k ih =>
    intro C hc hp he
    by_cases hle : (B \ C).card ≤ k
    · exact ih C hc hp hle
    obtain ⟨⟨p,r⟩,e⟩ := card_pos.mp (show 0 < (B \ C).card by omega)
    obtain ⟨er,en⟩ := mem_sdiff.mp e
    obtain ⟨D,hd,ed,eq⟩ := switch_at hN hc (show rel N.arcs p r from hb.1 er)
    refine ih D hd (step r hc hd eq hp) ?_
    have hlt : B \ D ⊂ B \ C := by
      refine ⟨?_,fun h => (mem_sdiff.mp (h e)).2 ed⟩
      rintro ⟨x,y⟩ hm
      obtain ⟨f,fn⟩ := mem_sdiff.mp hm
      refine mem_sdiff.mpr ⟨f,fun fc => fn ?_⟩
      by_cases hy : y = r
      · subst y
        exact switch_parent hN hb er f ▸ ed
      exact (eq x y hy).mpr fc
    have := card_lt_card hlt
    omega

end Recognition
end NearStackProof
