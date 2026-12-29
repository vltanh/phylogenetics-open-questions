module

public import AnomalyScore.Voting

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} {N : RootedNetwork V E X} {S : QuartetTree X → Prop}

/-- `thm:exact` Recognition of induced cut splits reconstructs the exact tree of blobs. -/
theorem exact_scan (hN : N.IsPhylogenetic) (r : X) (hS : Predicts S)
    (he : ∀ s : QuartetTree X, r ∈ s.taxa → (S s ↔ InducedCutSplit N s)) :
    scan r (ballots r S) = treeOfBlobs N := by
  classical
  let : Nonempty X := ⟨r⟩
  have hT := treeOfBlobs_isUnrootedTree hN
  have hR := scan_resolves r hT hS (fun s hr hd =>
    (he s hr).mpr (inducedCutSplit_of_displays_treeOfBlobs hN hd))
  refine Subset.antisymm ?_ hR.2
  intro A ha
  have hF := hT.isSplitFamily (hR.1.two_le_card_of_mem ha)
  have keep {B : Finset X} (hb : B ∈ clusters r (ballots r S)) (hn : B ≠ univ) :
      B ∈ treeOfBlobs N := by
    rcases (mem_clusters (hS.exclusive r)).mp hb with h | rfl | h
    · exact (hn h).elim
    · exact hF.singleton_mem _
    have hne := card_pos.mpr h.1
    have hr : r ∈ Bᶜ := mem_compl.mpr h.2.1
    have hr' := card_pos.mpr (show Bᶜ.Nonempty from ⟨_,hr⟩)
    by_cases hi : B.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hi
      exact hF.singleton_mem _
    by_cases hj : Bᶜ.card = 1
    · obtain ⟨j,hj'⟩ := card_eq_one.mp hj
      have hc := hT.compl_mem (hj'.symm ▸ hF.singleton_mem j : Bᶜ ∈ treeOfBlobs N)
      simpa using hc
    rcases corollary4_2 hN B (by omega) (by omega) with hc | hc
    · exact mem_filter.mpr ⟨mem_univ _, h.1, ⟨_,hr⟩, hc⟩
    obtain ⟨a,ha⟩ := h.1
    obtain ⟨y,hy,z,hz,hya,hzr,hbad⟩ := hc a ha r hr
    have hz' := mem_compl.mp hz
    have h4 := card_four_of_ne hya.symm (ne_of_mem_of_not_mem ha h.2.1)
      (ne_of_mem_of_not_mem ha hz') (ne_of_mem_of_not_mem hy h.2.1)
      (ne_of_mem_of_not_mem hy hz') hzr.symm
    have hw := (ballots_true h4).mp (h.2.2 a ha y hy hya z (mem_erase.mpr ⟨hzr,hz⟩))
    exact (hbad ((inducedCutSplit_quartetTree_iff h4).mp
      ((he _ (by simp [quartetTree_taxa])).mp hw))).elim
  rcases mem_unroot.mp ha with h | h
  · exact keep h.1 h.2
  · simpa using hT.compl_mem (keep h.1 h.2)

/-- `thm:exact` The cut-line and strict-winner test gives exact reconstruction. -/
theorem fit_eq (hN : N.IsPhylogenetic) (r : X) (p : QuartetTree X → ℝ)
    (hf : CutLineForward N p) (hc : CutLineConverse N p)
    (hp : ∀ s, InducedCutSplit N s → Winner (square p) s) :
    fit r p = treeOfBlobs N := by
  have hS : Predicts (revealed p) :=
    fun _ hs t ht ht' => winner_predicts _ _ hs.2 t ht ht'.2
  refine exact_scan hN r hS ?_
  intro s _
  constructor
  · rintro ⟨hl,hw⟩
    rcases (lineNull_iff hf hc s).mp hl with hs | hs
    · exact hs
    have hu := hf.star _ s.card_taxa hs
    obtain ⟨t,ht⟩ : s.alternatives.Nonempty := by
      rw [← card_pos, s.card_alternatives]
      decide
    have hlt := hw _ ht
    unfold square at hlt
    rw [hu t (mem_treesOn_taxa_of_mem_alternatives ht), hu s (mem_treesOn.mpr rfl)] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact fun hs => ⟨hf.line _ hs,hp _ hs⟩

end AnomalyScore
