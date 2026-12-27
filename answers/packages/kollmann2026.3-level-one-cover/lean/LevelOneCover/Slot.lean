module

public import LevelOneCover.Wide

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

lemma slot_iff : chooseCut b N p = some e ↔ Slot b N p e := by
  constructor
  · unfold chooseCut
    dsimp only
    split
    · rename_i h
      obtain ⟨n,a,c,u,v⟩ := h
      refine fun t => ⟨n,a,c,_,_,u,v,?_⟩
      split at t
      · exact Or.inl ⟨‹_›,(Option.some.inj t).symm⟩
      rename_i ne
      split at t
      · rename_i hp
        exact Or.inr ⟨ne,hp.1,hp.2.1,hp.2.2,(Option.some.inj t).symm⟩
      contradiction
    intro t;contradiction
  rintro ⟨n,a,c,u,v,hg,hh,h⟩
  rcases h with ⟨rfl,rfl⟩|⟨ne,d,e,ok,rfl⟩
  · simp [chooseCut,n,a,c,hg,hh]
  change (v,u) ∈ N.arcs at e
  simp [chooseCut,n,a,c,hg,hh,ne,d,e,ok]

lemma options_iff : p ∈ options b N ↔ ∃ e, Slot b N p e := by
  rw [options,mem_filter,mem_product,Option.isSome_iff_exists]
  simp only [slot_iff]
  exact and_iff_right_of_imp fun ⟨_,k⟩ => ⟨k.first,k.second⟩

lemma advance_cases (N : Network) (p : Pair) :
    advance b N p = N ∨ ∃ e, Slot b N p e := by
  rw [advance]
  split
  · exact .inl rfl
  exact .inr ⟨_,slot_iff.mp ‹_›⟩

lemma Slot.edge (h : Slot b N p e) : N.E e.1 e.2 := by
  obtain ⟨u,v,hu,hv,⟨_,rfl⟩|⟨_,_,he,_,rfl⟩⟩ := h.bases
  · exact (parents_unique.mp hu _).mpr rfl
  exact he

lemma Slot.legal (h : Slot b N p e) :
    2 ≤ N.outDegree e.1 ∧ (e.2 ∈ N.leaves ∧ e.2 = p.1 ∨ 2 ≤ N.inDegree e.2) := by
  obtain ⟨u,v,hu,hv,alt⟩ := h.bases
  have hx := (parents_unique.mp hu _).mpr rfl
  have hy := (parents_unique.mp hv _).mpr rfl
  have pair (w) (hw : N.E v w) (ne : w ≠ p.2) : 2 ≤ N.outDegree v := by
    have t : ({w,p.2} : Finset ℕ) ⊆ N.children v := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [*]
    simpa [ne,outDegree] using card_le_card t
  rcases alt with ⟨rfl,rfl⟩|⟨_,hi,he,_,rfl⟩
  · exact ⟨pair _ hx h.ne,.inl ⟨h.first,rfl⟩⟩
  have ne : u ≠ p.2 := fun e => hx.not_leaf (e.symm ▸ h.second)
  exact ⟨pair _ he ne,.inr hi⟩

lemma Slot.part (a : Slot b N p e) (h : N.Phylo) : N.Part (N.trim e) := by
  obtain ⟨d,t⟩ := a.legal
  exact ⟨N.trim_below _,h.trim_rooted a.edge (t.imp And.left id),robust_leaf_sub d⟩

lemma Slot.moves (a : Slot b N p e) (h : N.Phylo) :
    (N.trim e).Moves (advance b N p) ∧ (advance b N p).Stable := by
  rw [advance,slot_iff.mpr a]
  exact contract_normal (a.part h).reach (card_le_card (N.trim_below e).nodes)

lemma Slot.lt (a : Slot b N p e) (h : N.Phylo) :
    (advance b N p).arcs.card < N.arcs.card := by
  obtain ⟨m,s⟩ := a.moves h
  have eq := suppress_eq (a.part h).reach (card_le_card (N.trim_below e).nodes) m s
  rw [←eq]
  exact (suppress_card_le _ _).trans_lt (card_erase_lt_of_mem a.edge)

lemma Slot.changes (a : Slot b N p e) (h : N.Phylo) : advance b N p ≠ N :=
  fun t => by have z := a.lt h;rw [t] at z;omega

lemma Slot.arrow (a : Slot b N p e) (h : N.Phylo) : Arrow b N p (advance b N p) :=
  ⟨(a.moves h).2,e,a,(a.moves h).1⟩

lemma Arrow.play (a : Arrow b N p M) (h : N.Phylo) :
    M = advance b N p ∧ M ≠ N := by
  obtain ⟨s,e,t,m⟩ := a
  obtain ⟨n,k⟩ := t.moves h
  have eq := m.unique n s k
  exact ⟨eq,eq.symm ▸ t.changes h⟩

lemma Phylo.advance_display (h : N.Phylo) (b : Bool) (p : Pair) :
    N.Display (advance b N p) := by
  rcases advance_cases (b := b) N p with eq|⟨e,k⟩
  · rw [eq];exact h.full
  exact ⟨(k.moves h).2,_,k.part h,(k.moves h).1⟩

lemma Phylo.play (h : N.Phylo) (b : Bool) (p : Pair) : (advance b N p).Phylo :=
  h.display (h.advance_display b p)

lemma Slot.keep (a : Slot b N p e) (h : N.Phylo)
    (l : x ∈ N.leaves) (n : x ≠ p.1) : x ∈ (advance b N p).leaves := by
  rw [(a.moves h).1.leaves]
  apply trim_leaf_keep l
  rcases a.legal.2 with ⟨_,t⟩|t
  · exact t ▸ n.symm
  intro eq
  have d := h.hybrid _ a.edge.right t
  rw [eq,(mem_leaf.mp l).2] at d
  contradiction

lemma Phylo.keep (h : N.Phylo) (l : x ∈ N.leaves) (n : x ≠ p.1) :
    x ∈ (advance b N p).leaves := by
  rcases advance_cases (b := b) N p with eq|⟨e,k⟩
  · rwa [eq]
  exact k.keep h l n

end
end Network
end LevelOneCover
