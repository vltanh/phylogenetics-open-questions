module

public import AnchoredHybrids.RawDefs
public import AnchoredHybrids.Cost

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

lemma together_iff_peer : Together g x y ↔ Peer g x y := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have hs : SingleDelete (fun _ : V => True) := fun _ _ n => (n trivial).elim
      exact ReflTransGen.mono (fun _ _ e => e.2.2) _ _ (h _ hs trivial trivial)
    intro z hx hy
    have hs : SingleDelete (· ≠ z) :=
      fun _ _ a b => (not_not.mp a).trans (not_not.mp b).symm
    exact h _ hs hx hy
  intro h P hs hx hy
  by_cases all : ∀ z, P z
  · exact ReflTransGen.mono (fun _ _ e => ⟨all _,all _,e⟩) _ _ h.1
  push Not at all
  obtain ⟨z,hz⟩ := all
  have xz : x ≠ z := fun he => hz (he ▸ hx)
  have yz : y ≠ z := fun he => hz (he ▸ hy)
  exact Walk.relax (P:= (· ≠ z)) (h.2 z xz yz) (fun _ hn => hs.keep hz hn)

/-- `lem:verify` -/
theorem level_by_pairs [Fintype V] (g : DAG V) : Level g = pairLevel g := by
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    have hb := (mem_filter.mp hs).2
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hb.1
    apply Finset.le_sup_of_le (b:=(x,y))
    · exact mem_filter.mpr ⟨mem_univ _,ne,together_iff_peer.mp (block_peer hb hx hy)⟩
    apply card_le_card
    intro u hu
    obtain ⟨su,hh⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_univ _,hh,together_iff_peer.mp (block_peer hb su hx),
      together_iff_peer.mp (block_peer hb su hy)⟩
  apply Finset.sup_le
  rintro ⟨x,y⟩ e
  obtain ⟨_,ne,h⟩ := mem_filter.mp e
  apply le_trans _ (level_by_block (common_block g x y ne (together_iff_peer.mpr h)))
  apply card_le_card
  intro u hu
  obtain ⟨_,hh,px,py⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_around.mpr ⟨together_iff_peer.mpr px,together_iff_peer.mpr py⟩,hh⟩

end Proof

end AnchoredHybridsDraft
