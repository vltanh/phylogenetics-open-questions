module

public import ReticulateTargets.Parts

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U P : Network} {a b c x y : ℕ}

lemma Link.skip_out (h : B.Link x H) (_hh : H.Binary) (hp : (B.fill x H).Part P)
    (hx : x ∉ (B.upper x H P).leaves) : P = B.upper x H P := by
  have absent : x ∉ (B.upper x H P).nodes := by
    intro hx'
    have ho := (mem_leaf.mp h.hole).2
    have hle := ((upper_below B x H P).out_le x).trans ho.le
    exact hx (mem_leaf.mpr ⟨hx',Nat.eq_zero_of_le_zero hle⟩)
  have ne : B.root ≠ x := by
    intro e
    have hroot : (B.upper x H P).root = x := e
    exact absent (hroot ▸ root_mem _)
  have hr : P.root = B.root := hp.below.1.trans (remap_ne ne)
  have out (a : ℕ) (ha : a ∈ P.nodes) : a ∉ H.nodes := by
    have path := hp.reach.conn a ha
    clear ha
    induction path with
    | refl => rw [hr];exact h.above (root_mem _) ne
    | tail _ e ih =>
      rcases fill_edge.mp (hp.below.edge e) with ⟨z,hz,hz'⟩|he
      · have hu := (upper_edge (B := B) (x := x) (H := H) (P := P)).mpr
          ⟨hz,hz'.symm ▸ e⟩
        have nz : z ≠ x := fun e => absent (e ▸ hu.right)
        rw [remap_ne nz] at hz'
        rw [← hz']
        exact h.above hz.right nz
      exact (ih he.left).elim
  refine edge_ext hr ?_
  intro a b
  rw [upper_edge]
  constructor
  · intro e
    rcases fill_edge.mp (hp.below.edge e) with ⟨z,hz,rfl⟩|he
    · have hu : (B.upper x H P).E a z := upper_edge.mpr ⟨hz,e⟩
      have nz : z ≠ x := fun i => absent (i ▸ hu.right)
      rw [remap_ne nz] at e ⊢
      rw [remap_ne nz]
      exact ⟨hz,e⟩
    exact (out _ e.right he.right).elim
  rintro ⟨e,hp'⟩
  have nb : b ≠ x := fun he => absent (he ▸
    (show (B.upper x H P).E a b from upper_edge.mpr ⟨e,hp'⟩).right)
  rwa [remap_ne nb] at hp'

lemma Link.split_part (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (hp : (B.fill x H).Part P) :
    (B.Part P ∧ x ∉ P.leaves) ∨
    ∃ T U, B.Part T ∧ H.Part U ∧ x ∈ T.leaves ∧ P = T.fill x U := by
  have ht := h.upper_part hb hp
  by_cases hx : x ∈ (B.upper x H P).leaves
  · refine .inr ⟨_,_,ht,⟨lower_below H P,h.lower_rooted hh hp,?_⟩,hx,cut_eq hp.below⟩
    have k := (h.top_sub ht.below.nodes hx).bottom_sub (lower_below H P).nodes
    have sub := hp.leaves
    rw [cut_eq hp.below,k.leaves,h.leaves] at sub
    intro v hv
    have hv' := (lower_below H P).nodes (mem_leaf.mp hv).1
    rcases mem_union.mp (sub (mem_union_right _ hv)) with hn|hn
    · obtain ⟨ne,hn⟩ := mem_erase.mp hn
      exact (h.above (mem_leaf.mp hn).1 ne hv').elim
    exact hn
  exact .inl (by rw [h.skip_out hh hp hx]; exact ⟨ht,hx⟩)

lemma Link.display_iff (h : B.Link x H) (hb : B.Binary) (hh : H.Binary) :
    (B.fill x H).Display P ↔
    (B.Display P ∧ x ∉ P.leaves) ∨
    ∃ T U, B.Display T ∧ H.Display U ∧ x ∈ T.leaves ∧ P = T.fill x U := by
  constructor
  · rintro ⟨stable,Q,hq,m⟩
    rcases h.split_part hb hh hq with ⟨ht,hx⟩|⟨T,U,ht,hu,hx,rfl⟩
    · exact .inl ⟨⟨stable,Q,ht,m⟩,by rwa [m.leaves]⟩
    obtain ⟨mt,st⟩ := normalize ht.reach (le_refl _)
    obtain ⟨mu,su⟩ := normalize hu.reach (le_refl _)
    have k := (h.top_sub ht.below.nodes hx).bottom_sub hu.below.nodes
    have e := k.move (ht.loose hb) hu.reach mt mu
    have b := (mt.loose (ht.loose hb)).binary st
    have c := (mu.loose (hu.loose hh)).binary su
    have stable' := (((k.after_top mt).after_bottom mu).binary b c).stable
    exact .inr ⟨_,_,⟨st,_,ht,mt⟩,⟨su,_,hu,mu⟩,by rwa [mt.leaves],m.unique e stable stable'⟩
  rintro (⟨ht,hx⟩|⟨T,U,ht,hu,hx,rfl⟩)
  · exact h.skip_display ht hx
  exact h.build_display hb hh ht hu hx

end
end Network
end ReticulateTargets
