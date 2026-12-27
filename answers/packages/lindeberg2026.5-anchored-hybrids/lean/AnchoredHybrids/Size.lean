module

public import AnchoredHybrids.Shorten
public import AnchoredHybrids.Private

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

noncomputable def middle (g : DAG V) (p : V × V) : V :=
  if h : ∃ x, Edge g p.1 x ∧ Edge g x p.2 then Classical.choose h else p.1

lemma mid_of_unique (e : Edge g x u) (f : Edge g u y)
    (h : ∀ v, Edge g x v → Edge g v y → v = u) : middle g (x,y) = u := by
  have hp : ∃ z, Edge g x z ∧ Edge g z y := ⟨u,e,f⟩
  rw [middle,dite_eq_left hp]
  exact h _ (Classical.choose_spec hp).1 (Classical.choose_spec hp).2

variable [Fintype V]

noncomputable def hybrids (g : DAG V) := univ.filter (Hybrid g)

lemma mem_hybrids : x ∈ hybrids g ↔ Hybrid g x := by simp [hybrids]

lemma Frame.private_limit (fr : Frame g W S) :
    S.card ≤ (W.card + HybridCount g) * (1 + HybridCount g) := by
  let R := W ∪ hybrids g
  have sub : R ⊆ S := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact fr.marks h
    obtain ⟨_,_,e,_,_⟩ := hybrid_edge_iff.mp (mem_hybrids.mp h)
    exact (fr.active e).2
  have hs : (S \ R).card ≤ (hybrids g ×ˢ R).card := by
    apply card_le_card_of_surjOn (middle g)
    intro x hx
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    have nw : x ∉ W := fun hw => n (mem_union_left _ hw)
    have nh : ¬ Hybrid g x := fun hg => n (mem_union_right _ (mem_hybrids.mpr hg))
    obtain ⟨a,b,ha,hb,e,f,uniq⟩ := fr.private_ends h nw nh
    refine ⟨(a,b),mem_product.mpr ⟨mem_hybrids.mpr ha,?_⟩,mid_of_unique e f uniq⟩
    exact mem_union.mpr (hb.imp_right mem_hybrids.mpr)
  rw [card_product] at hs
  have hc : R.card ≤ W.card + HybridCount g := card_union_le _ _
  rw [← card_sdiff_add_card_eq_card sub]
  calc
    _ ≤ (hybrids g).card * R.card + R.card := Nat.add_le_add_right hs _
    _ = R.card * (1 + HybridCount g) := by
      change HybridCount g * R.card + _ = _
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ hc

lemma Frame.hybrid_limit (fr : Frame g W S) : HybridCount g ≤ hybridLimit W.card := by
  let packets := W ×ˢ W ×ˢ W
  let pool := fun t => (hybrids g).filter (Majority g t)
  have bucket (t : V × V × V) : (pool t).card ≤ W.card := by
    refine (level_charge g _ ?_ ?_).trans fr.small
    · exact fun _ hx => mem_hybrids.mp (mem_filter.mp hx).1
    exact fun _ hx _ hy => same_majority (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have sub : hybrids g ⊆ W ∪ packets.biUnion pool := by
    intro x hx
    by_cases hw : x ∈ W
    · exact mem_union_left _ hw
    have hg := mem_hybrids.mp hx
    obtain ⟨_,_,f,_,_⟩ := hybrid_edge_iff.mp hg
    obtain ⟨t,ht,hm⟩ := fr.majority (fr.active f).2 hw hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hx,hm⟩⟩)
  have hb := card_biUnion_le_card_mul packets pool W.card (fun t _ => bucket t)
  have ht := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb W.card))
  simpa only [packets,card_product,mul_assoc,hybridLimit,hybrids,HybridCount] using ht

lemma site_mono {m n : ℕ} (h : m ≤ n) : siteLimit m ≤ siteLimit n := by
  unfold siteLimit hybridLimit
  gcongr

/-- `thm:small` -/
theorem small_core (g : DAG V) (W : Finset V) :
    ∃ S : Finset V, W ⊆ S ∧ (∀ u ∈ S, Between g W u) ∧
      Slimmer (thin g S) g ∧ S.card ≤ siteLimit W.card := by
  obtain ⟨S,fr,h⟩ := choose_frame g W
  refine ⟨S,fr.marks,?_,h,fr.private_limit.trans ?_⟩
  · intro v hv
    obtain ⟨x,hx,y,hy,p,q⟩ := fr.between v hv
    exact ⟨x,hx,y,hy,thin_lift p,thin_lift q⟩
  have bound := fr.hybrid_limit
  unfold siteLimit
  gcongr

end Proof

end AnchoredHybridsDraft
