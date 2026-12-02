import QuartetTopology.ChallengeDefs

noncomputable section

open QuartetTopology

namespace QuartetTopologyTarget

theorem binary_minor : binaryMinor.det = (493 : ZMod 1009) := by
  sorry

theorem binary_open_overlap :
    ∃ z : Tensor 2, IsProbability z ∧ (∀ x, 0 < z x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Tensor 2, IsProbability p → WithinOpen p z ε →
        hasPositiveRepresentation .A .B p ∧ hasPositiveRepresentation .A .C p := by
  sorry

theorem certified_pair {q : ℕ} (hq : 3 ≤ q) (s t : Split) (m : Mixture q)
    (valid : m.isStochastic) (close : Within (mixtureLaw s t m) (witness q) (witnessRadius q)) :
    PairAB s t := by
  sorry

theorem positive_region {q : ℕ} (hq : 3 ≤ q) :
    ∃ base : Mixture q, base.isPositive ∧
      ∃ η : ℝ, 0 < η ∧ ∀ m : Mixture q, m.isStochastic → m.close base η →
        m.isPositive ∧ WithinOpen (mixtureLaw .A .B m) (witness q) (witnessRadius q) := by
  sorry

end QuartetTopologyTarget
