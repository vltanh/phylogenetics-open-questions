module
public import FastMulRFS.CoverageMarks
public import FastMulRFS.CounterexampleExpectation

@[expose] public section
namespace FastMulRFS.Counterexample
open Finset

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
/-- Restricted candidate splits with the outgroup present. `lem:marks` -/
theorem coverage_restrictions (R : Finset Taxon) (hg : 6 ∈ R) :
    (R ∉ informativeSets ∧ restricted rivalSplits R = restricted trueSplits R) ∨
    ((R ∈ informativeSets ∨ (2 ∈ R ∧ 3 ∈ R ∧ (4 ∈ R ↔ 5 ∉ R))) ∧
     restricted rivalSplits R \ restricted trueSplits R = {projectSplit R cladeTwo} ∧
     restricted trueSplits R \ restricted rivalSplits R = {projectSplit R cladeThree}) := by
  revert hg
  fin_cases R <;> decide

private lemma score_class {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (h : CoverageContract μ actual ideal seen marks bad C)
    (R : Finset Taxon) :
    sliceScore μ (fun x => marks x = R) ideal rivalSplits -
      sliceScore μ (fun x => marks x = R) ideal trueSplits =
      if R ∈ informativeSets then
        sliceMarginal μ (fun x => marks x = R) ideal (projectSplit R cladeTwo) -
        sliceMarginal μ (fun x => marks x = R) ideal (projectSplit R cladeThree) else 0 := by
  by_cases hg : 6 ∈ R
  · have hv : ∀ x, marks x = R → ValidAt (ideal x) R := fun x hx => hx ▸ h.valid x
    rw [slice_score_marginals μ _ ideal rivalSplits R hv,
      slice_score_marginals μ _ ideal trueSplits R hv]
    rcases coverage_restrictions R hg with ⟨hn,he⟩ | ⟨hr,ht,hb⟩
    · rw [ite_eq_right hn, he, sub_self]
    rw [← sum_sdiff_sub_sum_sdiff, ht, hb, sum_singleton, sum_singleton]
    split
    · rfl
    next hn =>
      obtain ⟨hc,hd,hef⟩ := hr.resolve_left hn
      rw [h.exchange R hg hc hd hef, sub_self]
  · have hn : R ∉ informativeSets := by
      intro hr
      apply hg
      simp only [informativeSets, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    have hempty : ∀ x, marks x ≠ R := fun x hx => hg (hx ▸ (h.anchor x).2)
    simp [hn, sliceScore, indicator, hempty]

private lemma class_sum {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (R : Finset Taxon) (hR : R ∈ informativeSets) :
    HasSum (fun j => indicator (keep R) * (cladeFactor C j *
      ((markedClade (j+1) (R.card-1) 2 : ℝ) - markedClade (j+1) (R.card-1) 3)))
      (indicator (keep R) * (sliceScore μ (fun x => marks x = R) ideal rivalSplits -
        sliceScore μ (fun x => marks x = R) ideal trueSplits)) := by
  rw [score_class μ actual ideal seen marks bad C h R, ite_eq_left hR]
  have h₂ := h.clade R hR 2 (.inl rfl)
  have h₃ := h.clade R hR 3 (.inr rfl)
  exact ((h₂.sub h₃).mul_left (indicator (keep R))).congr_fun fun j => by
    simp only [mul_sub]

/-- The thinned marked genealogy favors the rival under every species
filter accepting the full species set. `thm:coverage` -/
theorem coverage_ideal_margin {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hkeep : keep univ)
    (hfactor : ∀ j, 0 ≤ cladeFactor C j) :
    5 * cladeFactor C 5 ≤ ∑ x, μ.mass x * indicator (keep (marks x)) *
      (scoreDifference (ideal x) : ℝ) := by
  classical
  let f (R : Finset Taxon) := indicator (keep R) *
    (sliceScore μ (fun x => marks x = R) ideal rivalSplits -
     sliceScore μ (fun x => marks x = R) ideal trueSplits)
  have hs : (∑ R ∈ informativeSets, f R) =
      ∑ x, μ.mass x * indicator (keep (marks x)) * (scoreDifference (ideal x) : ℝ) := by
    rw [sum_subset (subset_univ informativeSets) (f := f) (by
      intro R _ hn
      unfold f
      rw [score_class μ actual ideal seen marks bad C h R, ite_eq_right hn, mul_zero])]
    unfold f
    simp_rw [← slice_difference, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (marks x)]
    · simp; ring
    · intro R _ hr
      simp [Ne.symm hr]
    · simp
  rw [← hs]
  have hc := class_sum μ actual ideal seen marks bad C h keep
  have hc' := (((hc core (by decide)).add (hc coreA (by decide))).add
    (hc coreB (by decide))).add (hc univ (by decide))
  have he : (∑ R ∈ informativeSets, f R) = f core + f coreA + f coreB + f univ := by
    unfold informativeSets
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    ring
  rw [he]
  refine hasSum_le (fun j => ?_) (hasSum_ite_eq 5 (5 * cladeFactor C 5)) hc'
  have hu : indicator (keep univ) = 1 := by simp [indicator, hkeep]
  simp only [show core.card = 5 by decide, show coreA.card = 6 by decide,
    show coreB.card = 6 by decide, show (univ : Finset Taxon).card = 7 by decide,
    show 5-1 = (4:ℕ) by decide, show 6-1 = (5:ℕ) by decide, show 7-1 = (6:ℕ) by decide, hu]
  have hm := marked_clade_margin (j+1) (indicator (keep core))
    (indicator (keep coreA) + indicator (keep coreB)) (indicator_nonneg _)
    (indicator_le_one _) (add_nonneg (indicator_nonneg _) (indicator_nonneg _))
    (by linarith [indicator_le_one (keep coreA), indicator_le_one (keep coreB)])
  have hm' := mul_le_mul_of_nonneg_left hm (hfactor j)
  by_cases hj : j = 5
  · subst j
    rw [ite_eq_left rfl]
    rw [ite_eq_left (by decide : 5+1 = (6:ℕ))] at hm'
    linarith only [hm']
  rw [ite_eq_right hj]
  rw [ite_eq_right (by omega : j+1 ≠ 6)] at hm'
  linarith only [hm']

end FastMulRFS.Counterexample
