module

public import LevelOneCover.Prune

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P Q : Network} {A : Finset Arc} {Y : Finset ℕ} {x y z : ℕ}

lemma Display.binary (h : N.Display M) (hb : N.Binary) : M.Binary := by
  obtain ⟨hs,P,hp,hm⟩ := h
  exact (hm.loose (hp.loose hb)).binary hs

lemma Display.leaves (h : N.Display M) : M.leaves ⊆ N.leaves := by
  obtain ⟨_,P,hp,hm⟩ := h
  rw [hm.leaves]
  exact hp.leaves

lemma Display.nodes (h : N.Display M) : M.nodes ⊆ N.nodes := by
  obtain ⟨_,P,hp,hm⟩ := h
  exact hm.nodes_sub.trans hp.below.nodes

lemma Display.ret (h : N.Display M) (hb : N.Binary) :
    M.reticulations ⊆ N.reticulations := by
  obtain ⟨_,P,hp,hm⟩ := h
  exact (hm.ret_subset (hp.loose hb)).trans (hp.below.ret hb)

lemma Binary.display (hb : N.Binary) : N.Display N :=
  ⟨hb.stable,N,⟨⟨rfl,Subset.rfl⟩,hb.rooted,Subset.rfl⟩,.refl⟩

lemma display_prune (hb : N.Binary) (h : N.PartialSwitching A)
    (hy : Y ⊆ N.leaves) (hn : Y.Nonempty) :
    N.Display (N.prune A Y) ∧ (N.prune A Y).leaves = Y := by
  obtain ⟨hp,he⟩ := traced_part hb h hy hn
  obtain ⟨hm,hs⟩ := normalize hp.reach (card_le_card hp.below.nodes)
  exact ⟨⟨hs,_,hp,hm⟩,hm.leaves.trans he⟩

end
end Network
end LevelOneCover
