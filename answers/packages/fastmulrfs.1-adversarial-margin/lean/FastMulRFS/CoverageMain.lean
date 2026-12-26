module
public import FastMulRFS.CoverageRates
public import FastMulRFS.CoverageSlices
public import FastMulRFS.CounterexampleEstimator

@[expose] public section
namespace FastMulRFS.Counterexample
open Finset Filter Topology

private lemma missing_species (R : Finset Taxon) (hg : 6 ∈ R)
    (keep : Finset Taxon → Prop) (hk : keep univ) :
    indicator (¬ keep R) ≤ ∑ i ∈ ingroup, indicator (i ∉ R) := by
  classical
  have hn : ∀ i ∈ ingroup, 0 ≤ indicator (i ∉ R) := fun _ _ => indicator_nonneg _
  by_cases hr : keep R
  · simpa [indicator, hr] using sum_nonneg hn
  have hm : ∃ i ∈ ingroup, i ∉ R := by
    by_contra! h
    have he : R = univ := by
      apply eq_univ_of_forall
      intro i
      have hi : i = 6 ∨ i ∈ ingroup := by fin_cases i <;> decide
      rcases hi with rfl | hi
      · exact hg
      · exact h i hi
    exact hr (he ▸ hk)
  obtain ⟨i,hi,hnr⟩ := hm
  apply le_trans _ (single_le_sum hn hi)
  simp [indicator, hnr, hr]

/-- Acceptance of complete families. `thm:coverage` -/
theorem coverage_acceptance {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (hC : 1000000 ≤ C)
    (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hk : keep univ) :
    1 - 7/C ≤ eventMass μ (fun x => keep (seen x)) ∧
    0 < eventMass μ (fun x => keep (seen x)) := by
  have hc : 0 < C := by linarith
  have hm : eventMass μ (fun x => ¬ keep (seen x)) ≤ 7/C := by
    calc
      _ ≤ ∑ x, μ.mass x * ∑ i ∈ ingroup, indicator (i ∉ seen x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (missing_species (seen x) (h.anchor x).1 keep hk) (μ.nonneg x)
      _ = ∑ i ∈ ingroup, eventMass μ (fun x => i ∉ seen x) := by
        simp_rw [mul_sum]
        exact sum_comm
      _ ≤ ∑ _i ∈ ingroup, (1/C+1/C^2) :=
        sum_le_sum fun i hi => (h.absence i hi).trans
          (add_le_add (dense_defect_and_absence C hC).2 le_rfl)
      _ ≤ _ := by
        rw [sum_const, show ingroup.card = 6 by decide, nsmul_eq_mul]
        norm_num
        field_simp
        linarith
  rw [event_complement μ (fun x => keep (seen x))] at hm
  have hi : 7/C < 1 := (div_lt_one hc).mpr (by linarith)
  constructor <;> linarith

private lemma gate_gap (o : Observation Split) (P : Prop) :
    -1 ≤ indicator P * (scoreDifference o : ℝ) ∧
    indicator P * (scoreDifference o : ℝ) ≤ 1 := by
  classical
  by_cases hp : P
  · simp only [indicator, ite_eq_left hp, one_mul]
    exact_mod_cast score_difference_bounds o
  · simp [indicator, hp]

private lemma dense_error {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (hC : 1000000 ≤ C)
    (h : CoverageContract μ actual ideal seen marks bad C) :
    eventMass μ bad ≤ 16/C^2 := by
  apply h.defect.trans
  apply (add_le_add (dense_defect_and_absence C hC).1 le_rfl).trans
  rw [← add_div]
  norm_num

/-- Positive score difference under species filtering. `thm:coverage` -/
theorem coverage_actual_margin {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (hC : 1000000 ≤ C)
    (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hk : keep univ) :
    1/(20000*C) ≤ ∑ x, μ.mass x * indicator (keep (seen x)) *
      (scoreDifference (actual x) : ℝ) := by
  classical
  have hc : 0 < C := by linarith
  have hm := dense_mass_bounds C hC
  have hi := coverage_ideal_margin μ actual ideal seen marks bad C h keep hk
    (fun j => mul_nonneg (hm.1 j).1 (by positivity))
  have hcoup : (∑ x, μ.mass x * indicator (keep (marks x)) *
      (scoreDifference (ideal x) : ℝ)) - 2*eventMass μ bad ≤
      ∑ x, μ.mass x * indicator (keep (seen x)) *
        (scoreDifference (actual x) : ℝ) := by
    unfold eventMass
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_assoc, mul_left_comm 2, ← mul_sub, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    by_cases hb : bad x
    · rw [show indicator (bad x) = 1 by simp [indicator,hb]]
      linarith only [(gate_gap (ideal x) (keep (marks x))).2,
        (gate_gap (actual x) (keep (seen x))).1]
    · simp [indicator,hb,(h.outside x hb).1,(h.outside x hb).2]
  apply le_trans _ hcoup
  have hf : 1/(12000*C) ≤ 5 * cladeFactor C 5 := by
    unfold cladeFactor
    norm_num
    have h0 : 0 ≤ C⁻¹ := by positivity
    have h5 := hm.2
    rw [one_div, mul_inv_rev] at h5
    norm_num at h5
    linarith only [h5,h0]
  have he : 1/(20000*C) ≤ 1/(12000*C) - 2*(16/C^2) := by
    field_simp
    linarith
  exact he.trans (sub_le_sub (hf.trans hi)
    (mul_le_mul_of_nonneg_left (dense_error μ actual ideal seen marks bad C hC h) (by norm_num)))

/-- Adverse probability and estimator exclusion under species filtering. `thm:coverage` -/
theorem coverage_filtered_failure {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (hC : 1000000 ≤ C)
    (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hk : keep univ)
    (ha : 0 < eventMass μ (fun x => keep (seen x)))
    (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (actual x)) →
      listScore actual rivalSplits xs ≤ listScore actual (select xs) xs) :
    eventMass (conditionedLaw μ (fun x => keep (seen x)) ha)
        (fun x => ¬ Compatible trueSplits (actual x)) ≤ 4000/C ∧
    Tendsto (fun m => familyExpectation (List.replicate m
        (conditionedLaw μ (fun x => keep (seen x)) ha))
      (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  classical
  have hc : 0 < C := by linarith
  constructor
  · obtain ⟨v,hv,hv'⟩ := h.visible
    have hq := adverse_event_cover μ actual ideal bad (fun x => (ideal x).splits ≠ ∅)
      (fun x hx => (h.outside x hx).1) (fun _ hx => not_not.mp hx)
    apply le_trans (conditioned_event_le μ _ _ ha)
    rw [div_le_iff₀ ha]
    calc
      _ ≤ 3840/C + 16/C^2 := hq.trans (add_le_add (dense_visibility_bound C hC v _ hv hv')
        (dense_error μ actual ideal seen marks bad C hC h))
      _ ≤ 4000/C * (1-7/C) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (coverage_acceptance μ actual ideal seen marks bad C hC h keep hk).1 (by positivity)
  apply estimator_iid_inconsistent _ actual select hopt
  · have hm := coverage_actual_margin μ actual ideal seen marks bad C hC h keep hk
    have hp := div_pos (lt_of_lt_of_le (by positivity) hm) ha
    rw [sum_div] at hp
    convert hp using 1
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : keep (seen x) <;> simp [conditionedLaw, indicator, hx, div_mul_eq_mul_div]
  · rw [conditioned_event_mass]
    apply div_pos _ ha
    exact lt_of_lt_of_le h.witness (eventMass_mono μ _ _
      (fun _ hx => ⟨hx.1 ▸ hk, hx.2⟩))

end FastMulRFS.Counterexample
