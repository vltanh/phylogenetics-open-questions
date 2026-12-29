module

public import AnomalyScore.Pipeline

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} [Fintype V] [Fintype E] [Nonempty X]
  {N : RootedNetwork V E X} {θ : MetricData E} {ρ : ℝ}

/-- `thm:model` The model law and the quartet table are linked at a fixed parameter. -/
theorem pointwise (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hf : CutLineForward N (nmscCF N θ ρ)) (hc : CutLineConverse N (nmscCF N θ ρ)) :
    (∀ r : X, fit r (nmscCF N θ ρ) = treeOfBlobs N) ∧
    (∀ T, Optimal (nmscCF N θ ρ) T → IsResolutionOf T (treeOfBlobs N)) ∧
    Tendsto (fun m => iidProb (nmscBinaryDist N θ ρ) m (Good (treeOfBlobs N)))
      atTop (𝓝 1) := by
  have hd := nmscBinaryDist_isDist hN hθ.isWeakMetric hρ
  have he : displayCF (nmscBinaryDist N θ ρ) Subtype.val = nmscCF N θ ρ :=
    funext fun s => displayCF_nmscBinaryDist hN s
  have hs (s : QuartetTree X) : ∑ v ∈ treesOn s.taxa, nmscCF N θ ρ v = 1 := by
    rw [← he]
    exact sum_displayCF_binaryGeneTree hd s.card_taxa
  have hw := induced_winner hN hs hf hc
  refine ⟨fun r => fit_eq hN r _ hf hc hw,
    square_optimal hN (fun s h => hw s (inducedCutSplit_of_displays_treeOfBlobs hN h))
      (NMSC.exchangeability hN hθ hρ),?_⟩
  refine pipeline hN hd ?_ ?_ ?_ ?_ <;> rw [he]
  · exact hf
  · exact hc
  · exact nmscCF_pos hN hθ hρ
  · exact NMSC.exchangeability hN hθ hρ

/-- `thm:model` For independent inheritance the necessary line conditions hold generically. -/
theorem generic_pipeline (N : RootedNetwork V E X) (hN : N.IsPhylogenetic)
    (hdeg : BlobDegreeAtMostThree N) :
    IsNullParams N {θ | N.IsMetric θ ∧ ¬ (
      (∀ r : X, fit r (nmscCF N θ 0) = treeOfBlobs N) ∧
      (∀ T, Optimal (nmscCF N θ 0) T → IsResolutionOf T (treeOfBlobs N)) ∧
      Tendsto (fun m => iidProb (nmscBinaryDist N θ 0) m (Good (treeOfBlobs N)))
        atTop (𝓝 1))} := by
  obtain ⟨hf,hc⟩ := cutLine_nmsc hN hdeg
  refine IsNullParams.mono hc ?_
  rintro θ ⟨hθ,hbad⟩
  exact ⟨hθ, fun h => hbad (pointwise hN hθ ⟨le_rfl,zero_le_one⟩ (hf θ hθ) h)⟩

/-- `thm:model` The actual gene-tree law gives a consistent estimator without a supplied tree. -/
theorem infer_network (N : RootedNetwork V E X) (hN : N.IsPhylogenetic)
    (hdeg : BlobDegreeAtMostThree N) :
    IsNullParams N {θ | N.IsMetric θ ∧ ¬
      Tendsto (fun m => iidProb (nmscBinaryDist N θ 0) m fun ω =>
        ∀ r o, estimate r o ω = treeOfBlobs N) atTop (𝓝 1)} := by
  refine IsNullParams.mono (generic_pipeline N hN hdeg) ?_
  rintro θ ⟨hθ,hbad⟩
  have hd := nmscBinaryDist_isDist hN hθ.isWeakMetric ⟨le_rfl,zero_le_one⟩
  refine ⟨hθ,fun h => hbad ?_⟩
  exact tendsto_iidProb_of_imp hd
    (Eventually.of_forall fun _ _ hh r o => hh.2 o _ (hh.1.1 r)) h.2.2

end AnomalyScore
