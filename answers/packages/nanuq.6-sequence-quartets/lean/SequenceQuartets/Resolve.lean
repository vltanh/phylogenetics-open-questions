module

public import SequenceQuartets.Quartet

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

omit [Fintype E] in
theorem unique_cut [Nonempty X] (hN : N.IsPhylogenetic) {s s' : QuartetTree X}
    (hs : InducedCutSplit N s) (hs' : GroveDisplays N s') (ht : s'.taxa = s.taxa) :
    s' = s := by
  obtain ⟨D, hD, _, e, hse⟩ := hs'
  obtain ⟨c, hc⟩ := Allman2023.InPassing.exists_parentChoice hD
  exact (isUnrootedTree_displayedSides hN c).displays_unique
    (Allman2023.InPassing.displays_displayedSides_of_splitOffAt hN c hc hse)
    (displays_displayedSides_of_inducedCutSplit hN c hs) ht

/-- The topology call is correct on agreement with rooted triples inside a quartet. -/
theorem resolve_correct (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {q : Finset X} (hq : q.card = 4) (T : Finset X → X → Prop)
    (hT : ∀ P ⊆ q, P.card = 2 → ∀ x ∈ q \ P, (T P x ↔ supports N P x)) :
    resolve T q = networkClass N q := by
  have key : ∀ s ∈ treesOn q, retains T s ↔ GroveDisplays N s := by
    intro s hs
    rw [← quartet_display hN hBin hLevel s]
    rw [← mem_treesOn.mp hs] at hT
    constructor <;> rintro ⟨P, hP, hw⟩ <;> refine ⟨P, hP, fun x hx => ?_⟩
    · exact (hT P (s.subset_taxa hP) (s.card_of_mem hP) x hx).mp (hw x hx)
    · exact (hT P (s.subset_taxa hP) (s.card_of_mem hP) x hx).mpr (hw x hx)
  by_cases ht : IsTreelike N q
  · obtain ⟨s, hs, hcut⟩ := ht
    have : Nonempty X := by obtain ⟨x, _⟩ := card_pos.mp (hq ▸ by decide : 0 < q.card); exact ⟨x⟩
    obtain ⟨c⟩ := Nanuq.nonempty_parentChoice hN
    have hg := NoILS.groveDisplays_of_displays hN c
      (displays_displayedSides_of_inducedCutSplit hN c hcut)
    have hu : ∃! r, r ∈ treesOn q ∧ retains T r := by
      refine ⟨s, ⟨hs, (key s hs).mpr hg⟩, fun r hr => ?_⟩
      exact unique_cut hN hcut ((key r hr.1).mp hr.2) ((mem_treesOn.mp hr.1).trans (mem_treesOn.mp hs).symm)
    have he : hu.choose = s := (hu.choose_spec.2 s ⟨hs, (key s hs).mpr hg⟩).symm
    rw [resolve, dite_eq_left hu, he, ← mem_treesOn.mp hs, networkClass_eq_tree hN hcut]
  · obtain ⟨a, b, ha, hb, hne, hga, hgb, _, _⟩ := exists_two_displayed hN hBin hLevel hq ht
    have hm : ¬ ∃! r, r ∈ treesOn q ∧ retains T r := by
      intro h
      exact hne (h.unique ⟨mem_treesOn.mpr ha, (key a (mem_treesOn.mpr ha)).mpr hga⟩
        ⟨mem_treesOn.mpr hb, (key b (mem_treesOn.mpr hb)).mpr hgb⟩)
    obtain ⟨s, hs, hng, _⟩ := exists_not_groveDisplays hN hBin hLevel hq ht
    have ht' : ¬ IsTreelike N s.taxa := by rwa [mem_treesOn.mp hs]
    have hn : ¬ retains T s := fun h => hng ((key s hs).mp h)
    have hu : ∃! r, r ∈ treesOn q ∧ ¬ retains T r := by
      refine ⟨s, ⟨hs, hn⟩, fun r hr => ?_⟩
      exact eq_of_not_groveDisplays hN hBin hLevel ht' hng
        (fun h => hr.2 ((key r hr.1).mpr h)) ((mem_treesOn.mp hr.1).trans (mem_treesOn.mp hs).symm)
    have he : hu.choose = s := (hu.choose_spec.2 s ⟨hs, hn⟩).symm
    rw [resolve, dite_eq_right hm, dite_eq_left hu, he, ← mem_treesOn.mp hs,
      networkClass_eq_cycle hN hBin hLevel ht' hng]

end SequenceQuartets
