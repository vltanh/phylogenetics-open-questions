module
public import IndelMoments.Channel

@[expose] public section

namespace IndelMoments

noncomputable section

open scoped BigOperators

/-- Formal part of `thm:ancestor`. -/
theorem recovered_parameters (p rho u : ℝ) (hp : p ≠ 0) (hr : rho ≠ 0) :
    recoveredInsertion (momentOne p rho) (momentTwo p rho u) = u ∧
    recoveredSurvival (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = p ∧
    recoveredCorrelation (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = rho := by
  have hz : recoveredZero (momentOne p rho) (momentTwo p rho u) = 1 - u := by
    unfold recoveredZero momentOne momentTwo
    field_simp [hp, hr]
  have hi : recoveredInsertion (momentOne p rho) (momentTwo p rho u) = u := by
    unfold recoveredInsertion
    rw [hz]
    ring
  have hs : recoveredSurvival (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = p := by
    unfold recoveredSurvival lengthRatio
    rw [hz]
    ring
  refine ⟨hi, hs, ?_⟩
  unfold recoveredCorrelation
  rw [hs]
  simp [momentOne, hp]

theorem moment_map_injective {p rho u p' rho' u' : ℝ}
    (hp : p ≠ 0) (hr : rho ≠ 0) (hp' : p' ≠ 0) (hr' : rho' ≠ 0)
    (ha : momentOne p rho = momentOne p' rho')
    (hb : momentTwo p rho u = momentTwo p' rho' u')
    (hc : lengthRatio p u = lengthRatio p' u') :
    p = p' ∧ rho = rho' ∧ u = u' := by
  have h := recovered_parameters p rho u hp hr
  have h' := recovered_parameters p' rho' u' hp' hr'
  rw [ha, hb, hc] at h
  exact ⟨h.2.1.symm.trans h'.2.1, h.2.2.symm.trans h'.2.2, h.1.symm.trans h'.1⟩

theorem moments_feasible {p rho u : ℝ} (h : Admissible p rho u) :
    FeasibleMoments (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) := by
  rcases h with ⟨hp, hp1, hr, hr1, hu, hu1⟩
  have hrec := recovered_parameters p rho u hp.ne' hr.ne'
  unfold FeasibleMoments
  rw [hrec.2.1]
  refine ⟨mul_pos hp hr, ?_, ?_, ?_, hp1⟩
  · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu1)
  · unfold momentTwo momentOne
    nlinarith [sq_nonneg (p * rho)]
  · unfold momentOne
    nlinarith

theorem feasible_recovery {a b r : ℝ} (h : FeasibleMoments a b r) :
    Admissible (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) ∧
    momentOne (recoveredSurvival a b r) (recoveredCorrelation a b r) = a ∧
    momentTwo (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) = b ∧
    lengthRatio (recoveredSurvival a b r) (recoveredInsertion a b) = r := by
  rcases h with ⟨ha, hb, hb1, hap, hp1⟩
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hp : 0 < recoveredSurvival a b r := lt_of_lt_of_le ha hap
  have hz0 : 0 ≤ recoveredZero a b := div_nonneg hb ha2.le
  have hz1 : recoveredZero a b ≤ 1 := by
    exact (div_le_one ha2).2 hb1
  have hr0 : 0 < recoveredCorrelation a b r := div_pos ha hp
  have hr1 : recoveredCorrelation a b r ≤ 1 := (div_le_one hp).2 hap
  have hfirst : momentOne (recoveredSurvival a b r) (recoveredCorrelation a b r) = a := by
    unfold momentOne recoveredCorrelation
    field_simp [hp.ne']
  refine ⟨⟨hp, hp1, hr0, hr1, ?_, ?_⟩, hfirst, ?_, ?_⟩
  · exact sub_nonneg.mpr hz1
  · unfold recoveredInsertion
    linarith
  · change (momentOne (recoveredSurvival a b r) (recoveredCorrelation a b r)) ^ 2 *
        (1 - recoveredInsertion a b) = b
    rw [hfirst]
    unfold recoveredInsertion recoveredZero
    field_simp [ha.ne']
    ring
  · unfold lengthRatio recoveredSurvival recoveredInsertion
    ring

/-- Complete image characterization, including probability-one insertion (b=0). Formal part of `thm:ancestor`. -/
theorem feasible_iff_exists {a b r : ℝ} :
    FeasibleMoments a b r ↔ ∃ p rho u : ℝ, Admissible p rho u ∧
      momentOne p rho = a ∧ momentTwo p rho u = b ∧ lengthRatio p u = r := by
  constructor
  · intro h
    exact ⟨_, _, _, feasible_recovery h⟩
  · rintro ⟨p, rho, u, h, rfl, rfl, rfl⟩
    exact moments_feasible h

/-! Arbitrary insertion distributions: these polynomial maps are justified by the
conditional history theorem, but the current package does not assert a Lean theorem
for an infinite-support insertion law. The explicit finite obstruction below uses
support {0,1,2}, for which h is the probability of zero insertions and g its mean. -/

def generalMoment (k : ℕ) (p rho h : ℝ) : ℝ :=
  (p * rho) ^ k * h ^ (k - 1)

theorem arbitrary_insertion_moment_obstruction (k : ℕ) :
    generalMoment k (3 / 4) (1 / 3) (1 / 2) =
      generalMoment k (1 / 2) (1 / 2) (1 / 2) ∧
    (3 / 4 : ℝ) + 1 / 2 = 1 / 2 + 3 / 4 := by
  constructor
  · unfold generalMoment
    norm_num
  · norm_num

end

end IndelMoments
