module

public import ClockRegions.Main

/-! Compared statements with the same signatures as the Challenge. -/

public section

open scoped BigOperators

namespace ClockRegionsChallenge

open ClockRegions

theorem inverse_iff (b d : ℝ) (I : MatchInterval)
    (hb : 0 < b ∧ b < 1) (hd : 0 ≤ d) (hI : I.Valid) :
    optionalContains (invert b I) d ↔ I.Contains (matchProbability b d) := by
  exact ClockRegions.inverse_iff b d I hb hd hI

theorem eliminate_rate {P : Type*} [Fintype P] (a : P → ℝ) (I : P → DistanceInterval)
    (ha : ∀ p : P, 0 ≤ a p) (hI : ∀ p : P, (I p).Valid) :
    positiveRateExists a I ↔ linearBounds a I := by
  exact ClockRegions.eliminate_rate a I ha hI

theorem joint_membership {L V P : Type*} [Fintype P]
    (T : TreeChart V P) (h : V → ℝ) (b : L → ℝ) (I : L → P → MatchInterval)
    (hb : ∀ j : L, 0 < b j ∧ b j < 1)
    (hI : ∀ (j : L) (p : P), (I j p).Valid) :
    JointRegion T h b I ↔
      T.WellAged h ∧ ∀ j : L, ∃ r : ℝ, 0 < r ∧
        ∀ p : P, (I j p).Contains (matchProbability (b j) (r * T.pairAges h p)) := by
  exact ClockRegions.joint_membership T h b I hb hI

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
  exact ClockRegions.joint_coverage T h b rates I mass errors α hh hb hr hI hmass htotal hmarginal hbudget

end ClockRegionsChallenge
