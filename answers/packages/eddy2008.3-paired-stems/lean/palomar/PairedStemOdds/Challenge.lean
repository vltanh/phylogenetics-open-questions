import PairedStemOdds.Defs

open scoped BigOperators Classical

namespace PairedStemOdds

theorem paired_marginals (P : PairRow) (a : Letter) :
    (∑ b, paired P a b) = 1/4 ∧ (∑ b, paired P b a) = 1/4 := by
  sorry

theorem tilted_pair_odds (P : PairRow) (g : Letter) :
    Real.exp (y P g) = 4 * P.π g := by
  sorry

theorem mean_pair_odds (P : PairRow) :
    (∑ g, Real.exp (y P g)) / 4 = 1 := by
  sorry

theorem uniform_word_total (n : ℕ) : uniformWord (fun _ : Word n => True) = 1 := by
  sorry

theorem tilted_word_total (P : PairRow) (n : ℕ) : ∑ w : Word n, tiltedMass P w = 1 := by
  sorry

theorem whole_walk_tilt (P : PairRow) {n : ℕ} (w : Word n) :
    Real.exp (partialScore P w n) = 4^n * tiltedMass P w := by
  sorry

theorem tilted_mean_positive (P : PairRow) : 0 < tiltedMean P := by
  sorry

theorem tilted_variance_positive (P : PairRow) : 0 < tiltedVariance P := by
  sorry

theorem depth_weights_total {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ depths m, depthWeight m j) = 1 := by
  sorry

theorem candidate_depth_placement_sum (m L : ℕ) (f : ℕ → ℝ) :
    (∑ bj ∈ candidates m L, f bj.2) =
      ∑ j ∈ depths m, ((L - 2*j - 2 : ℕ) : ℝ) * f j := by
  sorry

theorem normalizer_positive {m L : ℕ} (hm : 1 ≤ m) (hL : 5 ≤ L) :
    0 < normalizer m L := by
  sorry

theorem collapse_inside (P : PairRow) {m L : ℕ} (x : Word L) (hL : 5 ≤ L) (hm : 1 ≤ m) :
    insideOdds P m x = fragmentSum P m x / (gamma L * normalizer m L) := by
  sorry

theorem collapse_cyk (P : PairRow) {m L : ℕ} (x : Word L) (hL : 5 ≤ L) (hm : 1 ≤ m) :
    Real.exp (cyk P m x) = fragmentMax P m x / (gamma L * normalizer m L) := by
  sorry

theorem inside_unit_mean_of_candidate_means (P : PairRow) {m L : ℕ}
    (hL : 5 ≤ L) (hm : 1 ≤ m)
    (hmean : ∀ bj ∈ candidates m L, (∑ x : Word L, Real.exp (centerScore P x bj.1 bj.2) / 4^L) = 1) :
    (∑ x : Word L, insideOdds P m x / 4^L) = 1 := by
  sorry

theorem forest_label_distribution {n : ℕ} (root : Fin n → Bool) (parent : Fin n → Fin n)
    (lower : ∀ i, root i = false → parent i < i) (event : Word n → Prop) :
    uniformWord (fun x => event (forestEncode root parent x)) = uniformWord event := by
  sorry

theorem two_reflection_no_return (a b z : ℤ) (distinct : a ≠ b) (n : ℕ) (positive : 0 < n) :
    (fun x => 2*b - (2*a - x))^[n] z ≠ z := by
  sorry

theorem cyk_endpoint_bound (P : PairRow) {m L : ℕ} (x : Word L)
    (hm : 1 ≤ m) (hL : 5 ≤ L) :
    cyk P m x - scoreOffset m L ≤ m * maxScore P - span m * Real.log (p L) := by
  sorry

theorem cyk_endpoint_attained (P : PairRow) {m L b : ℕ} (x : Word L)
    (fit : feasible m L b m) (attains : centerScore P x b m = m * maxScore P) :
    cyk P m x - scoreOffset m L = m * maxScore P - span m * Real.log (p L) := by
  sorry

end PairedStemOdds
