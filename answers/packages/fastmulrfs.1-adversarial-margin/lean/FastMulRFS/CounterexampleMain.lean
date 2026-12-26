module
public import FastMulRFS.CounterexampleEstimator

@[expose] public section

namespace FastMulRFS.Counterexample
open scoped BigOperators
open Filter Topology
variable {Ω : Type*} [Fintype Ω]

/-- The new finite derivation: actual split marginals give partial-family
cancellation and a six-tip advantage, and the coupled histories transfer
that advantage to the literal FastMulRFS score. Formal part of `thm:countertransfer`. -/
theorem seven_taxon_positive_drift (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C) :
    explicitGap C ≤ ∑ x, μ.mass x*(scoreDifference (actual x) : ℝ) ∧
      0 < ∑ x, μ.mass x*(scoreDifference (actual x) : ℝ) := by
  let t := thinningPositive (birthParameter C) (exactlyOne (leafSurvival C))
  let r := thinningRatio (birthParameter C) (exactlyOne (leafSurvival C))
  have hpartial := partial_exchangeable_cancellation μ (fun x => bucket x = 0)
    ideal present hmodel.partial_small hmodel.partial_valid hmodel.pair_marginals
  have hsix := full_six_expectation μ (fun x => bucket x = 1) ideal t r
    hmodel.six_valid hmodel.six_two hmodel.six_three
  have hpartial' : (∑ x, μ.mass x*(if bucket x = 0 then
      (scoreDifference (ideal x) : ℝ) else 0)) = 0 := by
    convert hpartial using 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : bucket x = 0 <;> simp [hx]
  have hsix' : (∑ x, μ.mass x*(if bucket x = 1 then
      (scoreDifference (ideal x) : ℝ) else 0)) = t*(1-r)*r^5/972 := by
    convert hsix using 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : bucket x = 1 <;> simp [hx]
  have hi := ideal_score_assembly μ ideal bucket t r hpartial' hsix' hmodel.tail
  have hc := coupling_score_bound μ actual ideal bad hmodel.outside
  have hp := parameter_thinning_bounds C hC
  have he : eventMass μ bad ≤ 16/C^7 := by
    rw [hmodel.defect]
    exact parameter_defect_bound C hC
  exact counterexample_gap_bound C t r (eventMass μ bad) _ _ hC
    hp.1 hp.2.2.1 hp.2.2.2 he hi hc

/-- Formal part of `thm:countertransfer`. -/
theorem seven_taxon_small_adverse (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C) :
    eventMass μ (fun x => ¬ Compatible trueSplits (actual x)) ≤ adverseUpper C := by
  have hp := parameter_thinning_bounds C hC
  have hCp : 0 < C := by linarith
  have ht0 : 0 ≤ thinningPositive (birthParameter C) (exactlyOne (leafSurvival C)) :=
    le_trans (by positivity : 0 ≤ 4/C) hp.1
  have hr0 : 0 ≤ thinningRatio (birthParameter C) (exactlyOne (leafSurvival C)) :=
    le_trans (by positivity : 0 ≤ 2/C) hp.2.2.1
  have he : eventMass μ bad ≤ 16/C^7 := by
    rw [hmodel.defect]
    exact parameter_defect_bound C hC
  obtain ⟨large,hmass,hsmall⟩ := hmodel.four_copy_cover
  have hcover := adverse_event_cover μ actual ideal bad large hmodel.outside hsmall
  rw [hmass] at hcover
  exact adverse_parameter_bound C _ _ _ _ hC ht0 hp.2.1 hr0 hp.2.2.2 he hcover

/-- The actual exact selector, including its complete-family split search
space, returns the true seven-taxon tree with probability tending to zero. Formal part of `thm:countertransfer`. -/
theorem seven_taxon_inconsistent (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C)
    (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (actual x)) →
      listScore actual rivalSplits xs ≤ listScore actual (select xs) xs) :
    Tendsto (fun m => familyExpectation (List.replicate m μ)
      (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  exact estimator_iid_inconsistent μ actual select hopt
    (seven_taxon_positive_drift μ actual ideal present bucket bad C hC hmodel).2
    (lt_of_lt_of_le (rival_witness_positive C hC) hmodel.rival_witness)

/-- Empty-family filtering is represented explicitly. Every discarded
observation has zero score difference and every complete rival is accepted. Formal part of `thm:nothreshold`. -/
theorem retained_seven_taxon_inconsistent (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C)
    (accept : Ω → Prop) (ha : 0 < eventMass μ accept)
    (haccept : 4/C ≤ eventMass μ accept)
    (hzero : ∀ x, ¬ accept x → scoreDifference (actual x) = 0)
    (hW : ∀ x, FullWitness rivalSplits (actual x) → accept x)
    (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (actual x)) →
      listScore actual rivalSplits xs ≤ listScore actual (select xs) xs) :
    eventMass (conditionedLaw μ accept ha) (fun x => ¬ Compatible trueSplits (actual x)) ≤
        retainedAdverseUpper C ∧
      Tendsto (fun m => familyExpectation (List.replicate m (conditionedLaw μ accept ha))
        (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  have hq := seven_taxon_small_adverse μ actual ideal present bucket bad C hC hmodel
  constructor
  · apply le_trans (conditioned_event_le μ accept _ ha)
    exact retained_adverse_bound C _ _ hC (eventMass_nonneg μ _) hq haccept
  · apply estimator_iid_inconsistent (conditionedLaw μ accept ha) actual select hopt
    · rw [conditioned_score_difference μ actual accept ha hzero]
      exact div_pos
        (seven_taxon_positive_drift μ actual ideal present bucket bad C hC hmodel).2 ha
    · rw [conditioned_accepted_event μ accept _ ha hW]
      exact div_pos (lt_of_lt_of_le (rival_witness_positive C hC) hmodel.rival_witness) ha

/-- Quantified conclusion of the classical model contract: no positive
absolute bound on the retained-family adverse probability is sufficient,
even though the true and rival species trees remain fixed as C varies. Formal part of `thm:nothreshold`. -/
theorem no_absolute_adverse_threshold
    (μ : ℝ → FamilyLaw Ω) (actual ideal : ℝ → Ω → Observation Split)
    (present : ℝ → Ω → Finset Taxon) (bucket : ℝ → Ω → Fin 3)
    (bad accept : ℝ → Ω → Prop)
    (hmodel : ∀ C, 10000 ≤ C →
      SingletonYHKContract (μ C) (actual C) (ideal C) (present C) (bucket C) (bad C) C)
    (ha : ∀ C, 0 < eventMass (μ C) (accept C))
    (haccept : ∀ C, 10000 ≤ C → 4/C ≤ eventMass (μ C) (accept C))
    (hzero : ∀ C x, ¬ accept C x → scoreDifference (actual C x) = 0)
    (hW : ∀ C x, FullWitness rivalSplits (actual C x) → accept C x)
    (select : ℝ → List Ω → Finset Split)
    (hopt : ∀ C xs, (∃ x ∈ xs, FullWitness rivalSplits (actual C x)) →
      listScore (actual C) rivalSplits xs ≤ listScore (actual C) (select C xs) xs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 10000 ≤ C ∧
      eventMass (conditionedLaw (μ C) (accept C) (ha C))
        (fun x => ¬ Compatible trueSplits (actual C x)) < ε ∧
      Tendsto (fun m => familyExpectation
        (List.replicate m (conditionedLaw (μ C) (accept C) (ha C)))
        (fun xs => indicator (select C xs = trueSplits))) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨C,hC,hsmall⟩ := retained_adverse_vanishes ε hε
  have h := retained_seven_taxon_inconsistent (μ C) (actual C) (ideal C)
    (present C) (bucket C) (bad C) C hC (hmodel C hC)
    (accept C) (ha C) (haccept C hC) (hzero C) (hW C) (select C) (hopt C)
  exact ⟨C,hC,lt_of_le_of_lt h.1 hsmall,h.2⟩

end FastMulRFS.Counterexample
