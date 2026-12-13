module

public import ClockRegions.Defs

/-! Statements of the manuscript's three numbered results and the joint membership equivalence. -/

public section

open scoped BigOperators

namespace ClockRegions

/-- Proposition 1. A finite distance lies in the inverse exactly when its agreement is covered. -/
theorem inverse_iff (b d : ℝ) (I : MatchInterval)
    (hb : 0 < b ∧ b < 1) (hd : 0 ≤ d) (hI : I.Valid) :
    optionalContains (invert b I) d ↔ I.Contains (matchProbability b d) := by
  sorry

/-- Theorem 2. Project one shared positive rate out of a finite family of intervals. -/
theorem eliminate_rate {P : Type*} [Fintype P] (a : P → ℝ) (I : P → DistanceInterval)
    (ha : ∀ p : P, 0 ≤ a p) (hI : ∀ p : P, (I p).Valid) :
    positiveRateExists a I ↔ linearBounds a I := by
  constructor
  · rintro ⟨r, hr, hbound⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hprod : 0 < r * a p := lt_of_lt_of_le hp (hbound p).1
      by_contra! hnot
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le hnot)) hprod
    · intro q hq
      have huz : r * a q ≤ 0 := (hbound q).2 0 hq
      by_contra hne
      have hqa : 0 < a q := lt_of_le_of_ne (ha q) (Ne.symm hne)
      exact (not_lt_of_ge huz) (mul_pos hr hqa)
    · intro p q u hq
      have hlo := mul_le_mul_of_nonneg_right (hbound p).1 (ha q)
      have hhi := mul_le_mul_of_nonneg_right ((hbound q).2 u hq) (ha p)
      nlinarith
  · intro hlinear
    -- The manuscript takes the maximum lower rate bound and, if needed,
    -- half the least positive upper bound. The finite-extrema proof is pending.
    sorry

/-- After Theorem 2. The closed-age linear region exactly projects the match constraints. -/
theorem joint_membership {L V P : Type*} [Fintype P]
    (T : TreeChart V P) (h : V → ℝ) (b : L → ℝ) (I : L → P → MatchInterval)
    (hb : ∀ j : L, 0 < b j ∧ b j < 1)
    (hI : ∀ (j : L) (p : P), (I j p).Valid) :
    JointRegion T h b I ↔
      T.WellAged h ∧ ∀ j : L, ∃ r : ℝ, 0 < r ∧
        ∀ p : P, (I j p).Contains (matchProbability (b j) (r * T.pairAges h p)) := by
  sorry

/-- Theorem 3. Joint structural coverage under marginal interval bounds on a finite sample law. -/
theorem joint_coverage {L V P D : Type*} [Fintype L] [Fintype P] [Fintype D]
    (T : TreeChart V P) (h : V → ℝ) (b rates : L → ℝ)
    (I : D → L → P → MatchInterval) (mass : D → ℝ) (errors : L → P → ℝ) (α : ℝ)
    (hh : T.WellAged h)
    (hb : ∀ j : L, 0 < b j ∧ b j < 1)
    (hr : ∀ j : L, 0 < rates j)
    (hI : ∀ (d : D) (j : L) (p : P), (I d j p).Valid)
    (hmass : ∀ d : D, 0 ≤ mass d) (htotal : (∑ d : D, mass d) = 1)
    (hmarginal : ∀ (j : L) (p : P),
      eventMass mass (fun d =>
        ¬ (I d j p).Contains (matchProbability (b j) (rates j * T.pairAges h p)))
        ≤ errors j p)
    (hbudget : (∑ j : L, ∑ p : P, errors j p) ≤ α) :
    1 - α ≤ eventMass mass (fun d => JointRegion T h b (I d)) := by
  sorry

end ClockRegions
