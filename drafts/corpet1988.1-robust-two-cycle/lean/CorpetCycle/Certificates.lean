module

public import CorpetCycle.Defs

@[expose] public section

/-! Exhaustive integer certificates checked in the Lean kernel. -/

namespace CorpetCycle

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

private instance (f g : Feature) : Decidable (Dominates f g) := by
  unfold Dominates
  infer_instance

theorem trace_forall_of_all {T : List Trace} {p : Trace → Prop} [DecidablePred p]
    (h : T.all (fun t => decide (p t)) = true) : ∀ t ∈ T, p t := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

theorem trace_exists_of_any {T : List Trace} {p : Trace → Prop} [DecidablePred p]
    (h : T.any (fun t => decide (p t)) = true) : ∃ t ∈ T, p t := by
  obtain ⟨t, ht, hp⟩ := List.any_eq_true.mp h
  exact ⟨t, ht, of_decide_eq_true hp⟩

/-- Paper Lemma 2: the five actual profile merges have strict certificates. -/
theorem merge_certificates :
    ∀ c ∈ mergeCertificates, CertifiedMerge c.1 c.2.1 c.2.2 := by
  intro c hc
  fin_cases hc
  all_goals
    unfold CertifiedMerge
    constructor
    · decide +kernel
    · apply trace_forall_of_all
      decide +kernel

/-- Paper Lemma 3: ties at initialization have identical score features. -/
theorem initial_certificates : ∀ p ∈ pairs 4, CertifiedInitial p.1 p.2 := by
  intro p hp
  fin_cases hp
  all_goals
    unfold CertifiedInitial
    constructor
    · apply trace_exists_of_any
      decide +kernel
    · apply trace_forall_of_all
      decide +kernel

/-- Paper Lemma 4: all guide-tree decisions have strict certificates. -/
theorem guide_certificates :
    GuideACertificate initialFeature ∧
    GuideBCertificate (pairFeature alignmentA) ∧
    GuideACertificate (pairFeature alignmentB) := by
  unfold GuideACertificate GuideBCertificate FirstCertificate
  decide +kernel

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
