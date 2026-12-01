module

public import CorpetCycle.Uniform

@[expose] public section

namespace CorpetCycleChallenge

open CorpetCycle

theorem dominance_sound {f g : Feature} {θ : Parameters}
    (hθ : InBox θ) (h : Dominates f g) : eval g θ < eval f θ := by
  exact CorpetCycle.dominance_sound hθ h

theorem parameters_positive {θ : Parameters} (hθ : InBox θ) : ∀ i, 0 < θ i := by
  exact CorpetCycle.parameters_positive hθ

theorem merge_certificates :
    ∀ c ∈ mergeCertificates, CertifiedMerge c.1 c.2.1 c.2.2 := by
  exact CorpetCycle.merge_certificates

theorem initial_certificates : ∀ p ∈ pairs 4, CertifiedInitial p.1 p.2 := by
  exact CorpetCycle.initial_certificates

theorem guide_certificates :
    GuideACertificate initialFeature ∧
    GuideBCertificate (pairFeature alignmentA) ∧
    GuideACertificate (pairFeature alignmentB) := by
  exact CorpetCycle.guide_certificates

theorem reconstructed_alignments :
    canonical treeA rawA = alignmentA ∧ canonical treeB rawB = alignmentB := by
  exact CorpetCycle.reconstructed_alignments

theorem center_certificate_values :
    (mergeCertificates.map (fun c => centerScore (traceFeature c.1 c.2.1 c.2.2))) =
      [96,144,177,129,180] ∧
    ((pairs 4).map (fun p => centerScore (initialFeature p.1 p.2))) =
      [55,74,80,74,65,96] ∧
    ((pairs 4).map (fun p => centerScore (pairFeature alignmentA p.1 p.2))) =
      [55,51,80,74,61,96] ∧
    ((pairs 4).map (fun p => centerScore (pairFeature alignmentB p.1 p.2))) =
      [36,51,80,51,65,96] := by
  exact CorpetCycle.center_certificate_values

theorem robust_alignments {θ : Parameters} (hθ : InBox θ) :
    canonical treeA (progressive θ treeA) = alignmentA ∧
    canonical treeB (progressive θ treeB) = alignmentB := by
  exact CorpetCycle.robust_alignments hθ

theorem robust_initialization {θ : Parameters} (hθ : InBox θ) : initialTree θ = treeA := by
  exact CorpetCycle.robust_initialization hθ

theorem robust_cycle {θ : Parameters} (hθ : InBox θ) :
    next θ treeA = treeB ∧ next θ treeB = treeA := by
  exact CorpetCycle.robust_cycle hθ

theorem orbit_alternates {θ : Parameters} (hθ : InBox θ) (n : ℕ) :
    orbit θ (2*n) = treeA ∧ orbit θ (2*n+1) = treeB := by
  exact CorpetCycle.orbit_alternates hθ n

theorem not_eventually_constant {θ : Parameters} (hθ : InBox θ) :
    ¬∃ N t, ∀ n ≥ N, orbit θ n = t := by
  exact CorpetCycle.not_eventually_constant hθ

theorem no_strict_potential {θ : Parameters} (hθ : InBox θ) :
    ¬∃ V : Tree → ℝ, ∀ t, next θ t ≠ t → V t < V (next θ t) := by
  exact CorpetCycle.no_strict_potential hθ

theorem no_strict_decreasing_potential {θ : Parameters} (hθ : InBox θ) :
    ¬∃ V : Tree → ℝ, ∀ t, next θ t ≠ t → V (next θ t) < V t := by
  exact CorpetCycle.no_strict_decreasing_potential hθ

theorem center_score_drop :
    sumPairs centerParameters alignmentA = 417 ∧
    sumPairs centerParameters alignmentB = 379 ∧
    sumPairs centerParameters alignmentB < sumPairs centerParameters alignmentA := by
  exact CorpetCycle.center_score_drop

theorem boundary_tie :
    (∀ i, |boundaryParameters i - (center i : ℝ)| ≤ (4:ℝ)/5) ∧
    eval (pairFeature alignmentA 0 2 + pairFeature alignmentA 0 3) boundaryParameters =
    eval (pairFeature alignmentA 1 2 + pairFeature alignmentA 1 3) boundaryParameters := by
  exact CorpetCycle.boundary_tie

end CorpetCycleChallenge

namespace CorpetCycleUniformChallenge

open CorpetCycle (pairs pairFeature sumPairs)
open CorpetCycle.Uniform

theorem exact_certificates : ∀ c ∈ certificates, ExactMerge c.1 c.2.1 c.2.2 := by
  exact CorpetCycle.Uniform.exact_certificates

theorem exact_initial_certificates : ∀ p ∈ pairs 4, ExactInitial p.1 p.2 := by
  exact CorpetCycle.Uniform.exact_initial_certificates

theorem uniform_guide_strict :
    (∀ p ∈ pairs 4, p ≠ (0,1) → initialValue p.1 p.2 < initialValue 0 1) ∧
    (∀ p ∈ pairs 4, p ≠ (0,1) →
      integerScore (pairFeature alignmentU p.1 p.2) < integerScore (pairFeature alignmentU 0 1)) ∧
    (∀ p ∈ pairs 4, p ≠ (0,1) →
      integerScore (pairFeature alignmentV p.1 p.2) < integerScore (pairFeature alignmentV 0 1)) ∧
    initialValue 0 3 + initialValue 1 3 < initialValue 0 2 + initialValue 1 2 ∧
    2 * initialValue 2 3 < initialValue 0 2 + initialValue 1 2 ∧
    integerScore (pairFeature alignmentU 0 2) + integerScore (pairFeature alignmentU 1 2) <
      integerScore (pairFeature alignmentU 0 3) + integerScore (pairFeature alignmentU 1 3) ∧
    2 * integerScore (pairFeature alignmentU 2 3) <
      integerScore (pairFeature alignmentU 0 3) + integerScore (pairFeature alignmentU 1 3) ∧
    integerScore (pairFeature alignmentV 0 2) + integerScore (pairFeature alignmentV 1 2) <
      2 * integerScore (pairFeature alignmentV 2 3) ∧
    integerScore (pairFeature alignmentV 0 3) + integerScore (pairFeature alignmentV 1 3) <
      2 * integerScore (pairFeature alignmentV 2 3) := by
  exact CorpetCycle.Uniform.uniform_guide_strict

theorem uniform_cycle :
    initialTree = startTree ∧ next startTree = treeU ∧
    next treeU = treeV ∧ next treeV = treeU ∧ treeU ≠ treeV := by
  exact CorpetCycle.Uniform.uniform_cycle

theorem uniform_scores :
    sumPairs parameters alignmentU = 164 ∧ sumPairs parameters alignmentV = 151 := by
  exact CorpetCycle.Uniform.uniform_scores

end CorpetCycleUniformChallenge
