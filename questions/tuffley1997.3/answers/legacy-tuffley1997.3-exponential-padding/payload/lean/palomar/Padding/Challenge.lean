import Padding.Defs

/- Independent specification. No project proof module is imported.
The only intentional holes are the benchmark target theorems. -/

namespace PaddingChallenge
open Padding

theorem event_correct : ∀ (T : Topology) (χ : Character) (c : Mask),
    c ∈ event T χ ↔ Accepts T χ c := by
  sorry

theorem parsimony_values (m N : ℕ) :
    parsimony .t1 m N = 5*m+1 ∧ parsimony .t2 m N = 5*m+2 ∧
      parsimony .t3 m N = 6*m+2 := by
  sorry

theorem homogeneous_bound (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a*b*e*(a*c+b*d) ≤ (4/3125 : ℝ)*(a+b+c+d+e)^5 := by
  sorry

theorem likelihood_upper (m N : ℕ) (hN : 0 < N) (p : Params) (hp : valid p) :
    likelihood .t1 m N p ≤ max (largeUpper m N) (smallUpper m N) := by
  sorry

theorem witness_likelihood (m N : ℕ) :
    likelihood .t2 m N (witnessParams m N) = lowerWitness m N := by
  sorry

theorem scalar_separation (m : ℕ) (hm : 100 ≤ m) :
    max (largeUpper m (2 ^ m)) (smallUpper m (2 ^ m)) <
      lowerWitness m (2 ^ m) := by
  sorry

theorem exponential_conflict (m : ℕ) (hm : 100 ≤ m) :
    (∀ T : Topology, T ≠ .t1 → parsimony .t1 m (2^m) < parsimony T m (2^m)) ∧
    valid (witnessParams m (2^m)) ∧
    ∀ p : Params, valid p →
      likelihood .t1 m (2^m) p < likelihood .t2 m (2^m) (witnessParams m (2^m)) := by
  sorry

theorem eventual_threshold_lower (B : ℕ → ℕ) (hB : FamilyThreshold B)
    (m : ℕ) (hm : 100 ≤ m) : 2^m < B (4*m+1) := by
  sorry

theorem no_polynomial_threshold (C : ℝ) (d : ℕ) (hC : 0 ≤ C) :
    ¬∃ B : ℕ → ℕ, FamilyThreshold B ∧
      ∀ L : ℕ, 1 ≤ L → (B L : ℝ) ≤ C*(L : ℝ)^d := by
  sorry

end PaddingChallenge
