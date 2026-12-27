module
public import ClockRegions.Defs
import Mathlib.Tactic

@[expose] public noncomputable section

namespace ClockRegions

private theorem decreasing {b : ℝ} (hb : 0 < b ∧ b < 1) :
    StrictAntiOn (matchProbability b) (Set.Ici 0) := by
  intro x _ y _ h
  exact add_lt_add_of_le_of_lt le_rfl
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) (sub_pos.mpr hb.2))

private theorem match_distance {b p : ℝ} (hb : 0 < b ∧ b < 1) (hp : b < p) :
    matchProbability b (distanceAt b p) = p := by
  have h := sub_pos.mpr hb.2
  rw [matchProbability, distanceAt, neg_neg, Real.exp_log (div_pos (sub_pos.mpr hp) h),
    mul_div_cancel₀ _ h.ne', add_sub_cancel]

private theorem distance_nonneg {b p : ℝ} (hb : 0 < b ∧ b < 1) (hp : b < p)
    (h1 : p ≤ 1) : distanceAt b p ∈ Set.Ici 0 := by
  have h := sub_pos.mpr hb.2
  exact neg_nonneg.mpr (Real.log_nonpos (div_nonneg (sub_nonneg.mpr hp.le) h.le)
    ((div_le_one h).mpr (sub_le_sub_right h1 b)))

/-- Proposition 1. A finite distance lies in the inverse exactly when its agreement is covered. -/
theorem inverse_iff (b d : ℝ) (I : MatchInterval)
    (hb : 0 < b ∧ b < 1) (hd : 0 ≤ d) (hI : I.Valid) :
    optionalContains (invert b I) d ↔ I.Contains (matchProbability b d) := by
  have gt : b < matchProbability b d :=
    lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hb.2) (Real.exp_pos _))
  by_cases hu : I.upper ≤ b
  · have h := not_le.mpr (hu.trans_lt gt)
    simp [optionalContains, invert, hu, MatchInterval.Contains, h]
  have above := lt_of_not_ge hu
  have hd' : d ∈ Set.Ici (0 : ℝ) := hd
  have hhi := (decreasing hb).le_iff_ge hd' (distance_nonneg hb above hI.2.2)
  rw [match_distance hb above] at hhi
  by_cases hl : b < I.lower
  · have hlo := (decreasing hb).le_iff_ge
      (distance_nonneg hb hl (hI.2.1.trans hI.2.2)) hd'
    rw [match_distance hb hl] at hlo
    simp [optionalContains, invert, hu, hl, DistanceInterval.Contains,
      MatchInterval.Contains, hhi, hlo, and_comm]
  · have hlo := (le_of_not_gt hl).trans gt.le
    simp [optionalContains, invert, hu, hl, DistanceInterval.Contains,
      MatchInterval.Contains, hhi, hlo]

theorem inverse_valid (b : ℝ) (I : MatchInterval) (J : DistanceInterval)
    (hb : 0 < b ∧ b < 1) (hI : I.Valid) (eq : invert b I = some J) : J.Valid := by
  by_cases hu : I.upper ≤ b
  · simp [invert, hu] at eq
  rw [invert, ite_eq_right hu] at eq
  have he := Option.some.inj eq
  subst J
  have above := lt_of_not_ge hu
  have lower := distance_nonneg hb above hI.2.2
  refine ⟨lower, ?_⟩
  intro u h
  by_cases hl : b < I.lower
  · simp [hl] at h
    subst u
    have upper := distance_nonneg hb hl (hI.2.1.trans hI.2.2)
    apply ((decreasing hb).le_iff_ge upper lower).mp
    simpa only [match_distance hb hl, match_distance hb above] using hI.2.1
  · simp [hl] at h

end ClockRegions
