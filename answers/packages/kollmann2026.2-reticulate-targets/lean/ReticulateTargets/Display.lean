module

public import ReticulateTargets.Prune

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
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

lemma Display.pruning (h : N.Display M) (hb : N.Binary) :
    ∃ A, N.PartialSwitching A ∧ N.prune A M.leaves = M := by
  obtain ⟨hs,P,hp,hm⟩ := h
  refine ⟨_,hp.complete hb,?_⟩
  change suppress _ (N.traced _ M.leaves) = _
  rw [hm.leaves,hp.traced]
  exact suppress_eq hp.reach (card_le_card hp.below.nodes) hm hs

lemma Display.sub (h : N.Display M) (hb : N.Binary) : Subnetwork N M := by
  obtain ⟨A,ha,he⟩ := h.pruning hb
  have hm := h.binary hb
  exact ⟨hm,hm.clean.leaves,h.leaves,A,ha,by rw [he]; exact iso_refl _⟩

lemma sub_iff (h : N.Binary) :
    Subnetwork N M ↔ ∃ P, N.Display P ∧ IsoOnLeaves P M := by
  constructor
  · rintro ⟨_,ne,sub,A,ha,iso⟩
    exact ⟨_,(display_prune h ha sub ne).1,iso⟩
  rintro ⟨P,hp,iso⟩
  have hl := iso_leaves iso
  have pb := hp.binary h
  have hb : M.Binary := by
    obtain ⟨σ,rfl,_⟩ := iso_rep iso
    exact pb.ren σ
  obtain ⟨A,ha,he⟩ := hp.pruning h
  exact ⟨hb,hb.clean.leaves,hl.symm ▸ hp.leaves,A,ha,by rw [hl,he]; exact iso⟩

lemma mem_outputs (h : N.Binary) : M ∈ N.outputs ↔ N.Display M := by
  constructor
  · intro hm
    obtain ⟨A,ha,hb⟩ := mem_biUnion.mp hm
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨hn,hy'⟩ := mem_erase.mp hy
    exact (display_prune h (mem_filter.mp ha).2 (mem_powerset.mp hy')
      (ne_empty_iff_nonempty.mp hn)).1
  intro hm
  obtain ⟨A,ha,he⟩ := hm.pruning h
  exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha⟩,
    mem_image.mpr ⟨M.leaves,mem_erase.mpr ⟨(hm.binary h).clean.leaves.ne_empty,
      mem_powerset.mpr hm.leaves⟩,he⟩⟩

end
end Network
end ReticulateTargets
