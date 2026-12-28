module

public import LevelOneCover.WidePort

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

lemma Link.upper_advance (h : B.Link x H) (hb : B.Phylo) (hh : H.Phylo)
    (hf : p.1 ∈ B.leaves.erase x) (hs : p.2 ∈ B.leaves.erase x) (hp : Slot b B p e) :
    advance b (B.fill x H) p = (advance b B p).fill x H := by
  have ne : e.2 ≠ x := by
    rcases hp.legal.2 with ⟨_,eq⟩|hi
    · rw [eq]; exact (mem_erase.mp hf).1
    intro eq
    rw [eq] at hi
    have := hb.unit h.hole
    omega
  have ht := h.top_sub (B.trim_below e).nodes (trim_leaf_keep h.hole ne)
  have hm := (hp.moves hb).1
  have moves := ht.move_top hh.toRooted hm
  have hp' := (h.upper_slot hb hf hs).mpr hp
  have k := hp'.moves (h.phylo hb hh)
  rw [h.up_trim hp.edge ne] at k
  exact k.1.unique moves k.2 ((ht.after_top hm).phylo (hb.play b p) hh).normal

lemma Link.lower_advance (h : B.Link x H) (hb : B.Phylo) (hh : H.Phylo)
    (r : Inside b B x H) (hp : Slot true H p e) :
    advance b (B.fill x H) p = B.fill x (advance true H p) := by
  have hu := h.bottom_sub (H.trim_below e).nodes
  have hm := (hp.moves hh).1
  have moves := hu.move_bottom hb.toRooted (hb.unit h.hole) hm
  have hp' := (h.lower_slot hb hh r hp.first hp.second hp.ne).mpr hp
  have k := hp'.moves (h.phylo hb hh)
  rw [h.down_trim hp.edge] at k
  exact k.1.unique moves k.2 ((hu.after_bottom hm).phylo hb (hh.play true p)).normal

lemma Link.outer_advance (h : B.Link x H) (hb : B.Phylo) (hh : H.Phylo)
    (n₁ : p.1 ∉ H.leaves) (n₂ : p.2 ∉ H.leaves) (d₁ : p.1 ≠ x) (d₂ : p.2 ≠ x) :
    advance b (B.fill x H) p = (advance b B p).fill x H := by
  rcases advance_cases (b := b) B p with eq|⟨e,hp⟩
  · rw [eq]
    rcases advance_cases (b := b) (B.fill x H) p with g|⟨e,hp⟩
    · exact g
    have f := hp.first
    have s := hp.second
    rw [h.leaves,mem_union] at f s
    exact (((h.upper_slot hb (f.resolve_right n₁) (s.resolve_right n₂)).mp hp).changes hb eq).elim
  exact h.upper_advance hb hh (mem_erase.mpr ⟨d₁,hp.first⟩) (mem_erase.mpr ⟨d₂,hp.second⟩) hp

lemma Link.inner_advance (h : B.Link x H) (hb : B.Phylo) (hh : H.Phylo)
    (r : Inside b B x H) (n₁ : p.1 ∉ B.leaves.erase x) (n₂ : p.2 ∉ B.leaves.erase x) :
    advance b (B.fill x H) p = B.fill x (advance true H p) := by
  rcases advance_cases (b := true) H p with eq|⟨e,hp⟩
  · rw [eq]
    rcases advance_cases (b := b) (B.fill x H) p with g|⟨e,hp⟩
    · exact g
    have f := hp.first
    have s := hp.second
    rw [h.leaves,mem_union] at f s
    exact (((h.lower_slot hb hh r (f.resolve_left n₁) (s.resolve_left n₂) hp.ne).mp hp).changes
      hh eq).elim
  exact h.lower_advance hb hh r hp

lemma Link.up (l : B.Link x H) (h : B.Phylo) (k : H.Phylo) (r : B.root ≠ x)
    (s : Aligned b (B.fill x H) T) (z : H.arcs ≠ ∅) :
    (∃ p e, Slot b B p e ∧ p.1 ≠ x ∧ p.2 ≠ x ∧
      Aligned b ((advance b B p).fill x H) (advance b T p)) ∨
    (∃ p e, Slot true H p e ∧ Aligned b (B.fill x (advance true H p)) (advance b T p)) := by
  obtain ⟨p,e,a,q⟩ := s.peek (l.phylo h k) (fun t => z (fill_empty t))
  have ok : Inside b B x H := .inr (.inl r)
  rcases l.classify h k z a with ⟨m,n⟩|⟨m,n⟩
  · have u := (l.upper_slot h m n).mp a
    rw [l.upper_advance h k m n u] at q
    exact .inl ⟨_,_,u,(mem_erase.mp m).1,(mem_erase.mp n).1,q⟩
  have u := (l.lower_slot h k ok m n a.ne).mp a
  rw [l.lower_advance h k ok u] at q
  exact .inr ⟨_,_,u,q⟩

lemma Slot.root (s : Slot b B p e) (h : B.Phylo) (l : x ∈ B.leaves) (n : p.2 ≠ x)
    (a : p.1 ≠ x) : (advance b B p).root ≠ x := by
  intro q
  have r := tip_of_root (h.play b p).toRooted (q.symm ▸ h.keep l a.symm)
  have d := s.keep h s.second s.ne.symm
  rw [r,tip_leaves,mem_singleton,q] at d
  exact n d

end
end Network
end LevelOneCover
