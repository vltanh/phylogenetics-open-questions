module

public import CorpetCycle.Defs

@[expose] public section

/-! Exhaustive integer certificates. `decide` is kernel reduction, not native
    evaluation. This source is deliberately uncompiled in this draft. -/

namespace CorpetCycle

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Paper Lemma 2: the five actual profile merges have strict certificates. -/
theorem merge_certificates :
    ∀ c ∈ mergeCertificates, CertifiedMerge c.1 c.2.1 c.2.2 := by
  decide

/-- Paper Lemma 3: ties at initialization have identical score features. -/
theorem initial_certificates : ∀ p ∈ pairs 4, CertifiedInitial p.1 p.2 := by
  decide

/-- Paper Lemma 4: all guide-tree decisions have strict certificates. -/
theorem guide_certificates :
    GuideACertificate initialFeature ∧
    GuideBCertificate (pairFeature alignmentA) ∧
    GuideACertificate (pairFeature alignmentB) := by
  decide

/-- Paper Lemma 2: reconstructing the certified traces gives the displayed rows. -/
theorem reconstructed_alignments :
    canonical treeA rawA = alignmentA ∧ canonical treeB rawB = alignmentB := by
  decide

/-- The two different guide trees cannot be identified by orientation changes:
    their nontrivial three-leaf clusters have different leaf sets. -/
theorem trees_distinct : treeA ≠ treeB := by decide

/-- Center values for all five numerator maxima and all three pair-score tables. -/
theorem center_certificate_values :
    (mergeCertificates.map (fun c => centerScore (traceFeature c.1 c.2.1 c.2.2))) =
      [96,144,177,129,180] ∧
    ((pairs 4).map (fun p => centerScore (initialFeature p.1 p.2))) =
      [55,74,80,74,65,96] ∧
    ((pairs 4).map (fun p => centerScore (pairFeature alignmentA p.1 p.2))) =
      [55,51,80,74,61,96] ∧
    ((pairs 4).map (fun p => centerScore (pairFeature alignmentB p.1 p.2))) =
      [36,51,80,51,65,96] := by
  decide

end CorpetCycle
