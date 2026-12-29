module

public import AnomalyScore.Optimal
public import AnomalyScore.EventDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} {N : RootedNetwork V E X}
  {dist : BinaryGeneTree X → ℝ}

/-- `lem:line` The line procedure is simultaneously correct on all valid inputs and all options. -/
theorem tests_consistency (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hf : CutLineForward N (displayCF dist Subtype.val))
    (hc : CutLineConverse N (displayCF dist Subtype.val))
    (hp : ∀ s, 0 < displayCF dist Subtype.val s) :
    Tendsto (fun m => iidProb dist m (TestsCorrect (treeOfBlobs N))) atTop (𝓝 1) := by
  let : Fintype QuartetType := ⟨{.bi,.mul,.quad},by intro x; cases x <;> simp⟩
  let : Fintype SelectionRule := ⟨{.early,.late},by intro x; cases x <;> simp⟩
  let : Fintype StarTest := ⟨{.lrt,.pearson},by intro x; cases x <;> simp⟩
  let : Fintype TestCorrection := ⟨{.bon,.cauchy,.bbc,.cbc},by intro x; cases x <;> simp⟩
  let : Fintype ECToBlobOptions := Fintype.ofSurjective
    (fun x : QuartetType × TestCorrection × SelectionRule × StarTest =>
      (⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ : ECToBlobOptions))
    (fun o => ⟨⟨o.qType,o.testCo,o.rule,o.starTest⟩,rfl⟩)
  let F := {U : Finset (Finset X) // IsResolutionOf U (treeOfBlobs N)}
  let Ev (o : ECToBlobOptions) (U : F) (m : ℕ) (ω : Fin m → BinaryGeneTree X) :=
    ectoblobLine o (alphaSeq m) (betaSeq m) (quartetCount Subtype.val ω) U.val = treeOfBlobs N
  have h1 (o : ECToBlobOptions) := tendsto_iidProb_forall hd (Ev o)
    (fun U => consistency_line N hN dist hd hf hc hp U.val U.property o)
  have h2 := tendsto_iidProb_forall hd (fun o m ω => ∀ U, Ev o U m ω) h1
  exact tendsto_iidProb_of_imp hd (Eventually.of_forall fun _ _ h o U hu => h o ⟨U,hu⟩) h2

/-- `thm:combined` The local estimator and line procedure may use the same data. -/
theorem scan_pipeline (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hf : CutLineForward N (displayCF dist Subtype.val))
    (hc : CutLineConverse N (displayCF dist Subtype.val))
    (hp : ∀ s, 0 < displayCF dist Subtype.val s) :
    Tendsto (fun m => iidProb dist m fun ω => ∀ r o, estimate r o ω = treeOfBlobs N)
      atTop (𝓝 1) := by
  have hs (r : X) :
      Tendsto (fun m => iidProb dist m fun ω =>
        IsResolutionOf (start r (plugin ω)) (treeOfBlobs N)) atTop (𝓝 1) := by
    let : Nonempty X := ⟨r⟩
    refine start_consistency hd (treeOfBlobs_isUnrootedTree hN) ?_
    intro s h
    exact induced_winner hN (fun t => sum_displayCF_binaryGeneTree hd t.card_taxa) hf hc s
      (inducedCutSplit_of_displays_treeOfBlobs hN (mem_filter.mp h).2.2)
  have h₁ := tendsto_iidProb_forall hd (fun r _ ω =>
    IsResolutionOf (start r (plugin ω)) (treeOfBlobs N)) hs
  have h₂ := tendsto_iidProb_and hd h₁ (tests_consistency hN hd hf hc hp)
  exact tendsto_iidProb_of_imp hd (Eventually.of_forall fun _ _ h r o => h.2 o _ (h.1 r)) h₂

/-- `thm:combined` Cut exchangeability extends the simultaneous event to optimized starting trees. -/
theorem pipeline (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hf : CutLineForward N (displayCF dist Subtype.val))
    (hc : CutLineConverse N (displayCF dist Subtype.val))
    (hp : ∀ s, 0 < displayCF dist Subtype.val s)
    (hx : CutExchangeable N (displayCF dist Subtype.val)) :
    Tendsto (fun m => iidProb dist m (Good (treeOfBlobs N))) atTop (𝓝 1) := by
  have hw (s : QuartetTree X) (hs : Displays (treeOfBlobs N) s) :=
    induced_winner hN (fun t => sum_displayCF_binaryGeneTree hd t.card_taxa) hf hc s
      (inducedCutSplit_of_displays_treeOfBlobs hN hs)
  have hs (r : X) :
      Tendsto (fun m => iidProb dist m fun ω =>
        IsResolutionOf (start r (plugin ω)) (treeOfBlobs N)) atTop (𝓝 1) := by
    let : Nonempty X := ⟨r⟩
    exact start_consistency hd (treeOfBlobs_isUnrootedTree hN)
      (fun s h => hw s (mem_filter.mp h).2.2)
  have h₁ := tendsto_iidProb_forall hd (fun r _ ω =>
    IsResolutionOf (start r (plugin ω)) (treeOfBlobs N)) hs
  have h₂ := all_starts hN hd hw (fun s h => hf.line s
    (inducedCutSplit_of_displays_treeOfBlobs hN h)) hx
  exact tendsto_iidProb_and hd (tendsto_iidProb_and hd h₁ h₂) (tests_consistency hN hd hf hc hp)

end AnomalyScore
