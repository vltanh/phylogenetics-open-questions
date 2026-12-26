module
public import ShortTBR.Uniform

@[expose] public noncomputable section

namespace ShortTBR.GraphGoals
open ShortTBR

def pointwise : Prop := ∀ (n : ℕ) (_ : 4 ≤ n) (g h : Edges) (_ : TBR n g h) (t : Pattern n),
    |difference g h t| ≤ 1

def positive_gap : Prop := ∀ (n : ℕ) (_ : 4 ≤ n) (g h : Edges) (_ : TBR n g h)
    (p : ℝ) (_ : 0 < p) (_ : p ≤ 1/400000),
    p/2 ≤ meanGap n p g h

def finite_sample : Prop := ∀ (n m : ℕ) (_ : 4 ≤ n) (_ : 0 < m) (g : Edges) (_ : Tree n g)
    (p : ℝ) (_ : 0 < p) (_ : p ≤ 1/400000),
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*p/40)

def bounded_ratio : Prop := ∀ (n m K : ℕ) (_ : 4 ≤ n) (_ : 0 < m) (_ : 0 < K)
    (P : ℝ) (_ : 0 < P) (_ : P ≤ 1/(400000*(K:ℝ)^3))
    (g : Edges) (_ : Tree n g) (rates : (ℕ × ℕ) → ℝ)
    (_ : ∀ e ∈ g, P/K ≤ rates e ∧ rates e ≤ P),
    (∀ h, TBR n g h → P/(2*K:ℝ) ≤ weightedMeanGap n rates g h) ∧
    weightedLossRisk n m rates g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*P/(40*(K:ℝ)^2))

end ShortTBR.GraphGoals
