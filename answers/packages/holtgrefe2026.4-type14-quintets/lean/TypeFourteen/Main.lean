import TypeFourteen.Defs

namespace TypeFourteen

/-- Theorem 1. The ratio of a two-left and a one-left switch determines the
    missing inheritance probability. Taken together, mixed masses identify
    all three probabilities relative to the indicated direction. -/
theorem mixed_switch_masses_identify (p z : Inheritance) (hp : positive p)
    (hz : positive z)
    (h : ∀ s, mixed s → switchMass p s = switchMass z s) :
    p = z := by
  sorry

/-- Theorem 1. Opposite top orders match exactly under complement and balance. -/
theorem quintet_reversal_balance (p q : Inheritance) (hp : positive p)
    (hq : positive q) :
    quintetAgreesAcrossReversal p q ↔ q = complement p ∧ leftMass p = rightMass p := by
  sorry

/-- Theorem 2. The off-diagonal products have only the homogeneous
    complement ambiguity, or identify the vector directly. -/
theorem quartet_mixed_identification (p z : Inheritance) (hp : positive p)
    (hz : positive z) (h : quartetMixedAgrees p z) :
    z = p ∨ ((∀ i j, p i = p j) ∧ z = complement p) := by
  sorry

/-- Theorem 3. Mass of the two positive, orientation-specific extremes. -/
theorem sextet_directional_mass_positive (p : Inheritance) (hp : positive p) :
    0 < leftMass p + rightMass p := by
  sorry

/-- Corollary 4. Error at most epsilon for each event retains a witness gap
    of at least w minus twice epsilon. -/
theorem perturbed_witness_gap (w favored opposite epsilon : ℝ)
    (hf : w - epsilon ≤ favored) (ho : opposite ≤ epsilon) :
    w - 2 * epsilon ≤ favored - opposite := by
  sorry

/-- Section 4. Metric distances with a common pendant offset separate the
    two orders by twice the positive top-side separation. -/
theorem metric_witness_sign (pendant d : ℝ) (hd : 0 < d) :
    (pendant - d) - (pendant + d) < 0 ∧
    0 < (pendant + d) - (pendant - d) := by
  sorry

end TypeFourteen
