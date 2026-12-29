module
public import ShortTBR.Model

@[expose] public noncomputable section

namespace ShortTBRChallenge
open ShortTBR

theorem pointwise (n : ℕ) (hn : 4 ≤ n) (g h : Edges) (hm : TBR n g h) (t : Pattern n) :
    |difference g h t| ≤ 1 := by
  sorry

theorem positive_gap (n : ℕ) (hn : 4 ≤ n) (g h : Edges) (hm : TBR n g h)
    (p : ℝ) (hp : 0 < p) (hs : p ≤ 1/400000) :
    p/2 ≤ meanGap n p g h := by
  sorry

theorem finite_sample (n m : ℕ) (hn : 4 ≤ n) (hm : 0 < m) (g : Edges) (hg : Tree n g)
    (p : ℝ) (hp : 0 < p) (hs : p ≤ 1/400000) :
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*p/40) := by
  sorry

theorem bounded_ratio (n m K : ℕ) (hn : 4 ≤ n) (hm : 0 < m) (hK : 0 < K)
    (P : ℝ) (hP : 0 < P) (hsmall : P ≤ 1/(400000*(K:ℝ)^3))
    (g : Edges) (hg : Tree n g) (rates : (ℕ × ℕ) → ℝ)
    (hr : ∀ e ∈ g, P/K ≤ rates e ∧ rates e ≤ P) :
    (∀ h, TBR n g h → P/(2*K:ℝ) ≤ weightedMeanGap n rates g h) ∧
    weightedLossRisk n m rates g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*P/(40*(K:ℝ)^2)) := by
  sorry

end ShortTBRChallenge
