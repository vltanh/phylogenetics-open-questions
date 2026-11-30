import Padding.Main

/- The specification statements are repeated verbatim and proved from the library.
Source-audited draft; compilation has not been requested or performed. -/

namespace PaddingChallenge
open Padding

theorem event_correct : ∀ (T : Topology) (χ : Character) (c : Mask),
    c ∈ event T χ ↔ Accepts T χ c := by
  exact Padding.event_correct

theorem parsimony_values (m N : ℕ) :
    parsimony .t1 m N = 5*m+1 ∧ parsimony .t2 m N = 5*m+2 ∧
      parsimony .t3 m N = 6*m+2 := by
  exact Padding.parsimony_values m N

theorem homogeneous_bound (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a*b*e*(a*c+b*d) ≤ (4/3125 : ℝ)*(a+b+c+d+e)^5 := by
  exact Padding.homogeneous_bound a b c d e ha hb hc hd he

theorem likelihood_upper (m N : ℕ) (hN : 0 < N) (p : Params) (hp : valid p) :
    likelihood .t1 m N p ≤ max (largeUpper m N) (smallUpper m N) := by
  exact Padding.likelihood_upper m N hN p hp

theorem witness_likelihood (m N : ℕ) :
    likelihood .t2 m N (witnessParams m N) = lowerWitness m N := by
  exact Padding.witness_likelihood m N

theorem scalar_separation (m : ℕ) (hm : 100 ≤ m) :
    max (largeUpper m (2 ^ m)) (smallUpper m (2 ^ m)) <
      lowerWitness m (2 ^ m) := by
  exact Padding.scalar_separation m hm

theorem exponential_conflict (m : ℕ) (hm : 100 ≤ m) :
    (∀ T : Topology, T ≠ .t1 → parsimony .t1 m (2^m) < parsimony T m (2^m)) ∧
    valid (witnessParams m (2^m)) ∧
    ∀ p : Params, valid p →
      likelihood .t1 m (2^m) p < likelihood .t2 m (2^m) (witnessParams m (2^m)) := by
  exact Padding.exponential_conflict m hm

theorem eventual_threshold_lower (B : ℕ → ℕ) (hB : FamilyThreshold B)
    (m : ℕ) (hm : 100 ≤ m) : 2^m < B (4*m+1) := by
  exact Padding.eventual_threshold_lower B hB m hm

theorem no_polynomial_threshold (C : ℝ) (d : ℕ) (hC : 0 ≤ C) :
    ¬∃ B : ℕ → ℕ, FamilyThreshold B ∧
      ∀ L : ℕ, 1 ≤ L → (B L : ℝ) ≤ C*(L : ℝ)^d := by
  exact Padding.no_polynomial_threshold C d hC

end PaddingChallenge
