module

public import LogDetBound.RangeDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace LogDetBound

noncomputable section

open Real

/-- One contrast mode under constant population size N, starting at age t. -/
def mode (N t r : ℝ) : ℝ := exp (-r * t) / (1 + r * N)

def age (N x : ℝ) : ℝ := -log ((1+N)*x)

/-- A branch with merger hazard r, unit contrast decay and continuation w. -/
def stretch (r a b w : ℝ) : ℝ :=
  exp (-a) * (r / (1+r)) * (1 - exp (-(1+r)*(b-a))) + exp (-r*(b-a)) * w

/-- Unit-rate contrast for the two sisters at a 3₂ hybrid.
The lower arm has zero length. -/
def atHybrid (N r s T q : ℝ) : ℝ :=
  q^2 * mode N s 1 + (1-q)^2 * stretch r s T (mode N T 1) + 2*q*(1-q)*mode N T 1

/-- Both start ages receive equal weight. -/
def earlyMean (N r a b s T q : ℝ) : ℝ :=
  (stretch r a s (atHybrid N r s T q) + stretch r b s (atHybrid N r s T q)) / 2

def betweenModes (N a T q r : ℝ) : ℝ :=
  q * mode N a r + (1-q) * mode N T r

/-- A single fast contrast and m slower ones on the balanced cycle. -/
def balancedValue (m : ℕ) (e a T q : ℝ) : ℝ :=
  betweenModes e a T q 1 * betweenModes e a T q e ^ m

def topAge (m : ℕ) (z e : ℝ) : ℝ :=
  -log ((1+e) * (1+e*e)^m * z) / (1 + (m : ℝ) * e)

/-- Scalar site-frequency witnesses. Here m+2 is the alphabet size. -/
def witness (s : Shape) (m : ℕ) (x y z : ℝ) : Prop :=
  match s with
  | .tree =>
    ∃ N a b c d : ℝ, 0 < N ∧ 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      x = ((mode N a 1 + mode N b 1) / 2) ^ (m+1) ∧
      y = ((mode N c 1 + mode N d 1) / 2) ^ (m+1) ∧ z = y
  | .triangle =>
    ∃ N r a b s T q : ℝ, 0 < N ∧ 0 < r ∧ 0 < a ∧ a < b ∧ b < s ∧ s < T ∧
      0 < q ∧ q < 1 ∧ x = earlyMean N r a b s T q ^ (m+1) ∧
      y = betweenModes N s T q 1 ^ (m+1) ∧ z = y
  | .balanced =>
    ∃ e a b T q : ℝ, 0 < e ∧ e < 1 ∧ 0 < a ∧ 0 < b ∧ a < T ∧ b < T ∧
      0 < q ∧ q < 1 ∧ x = balancedValue m e a T q ∧
      y = balancedValue m e b T (1-q) ∧ z = mode e T 1 * mode e T e ^ m
  | .skew =>
    ∃ N a b T q : ℝ, 0 < N ∧ 0 < a ∧ a < b ∧ b < T ∧ 0 < q ∧ q < 1 ∧
      x = betweenModes N b T q 1 ^ (m+1) ∧ y = betweenModes N a T q 1 ^ (m+1) ∧
      z = mode N b 1 ^ (m+1)

end

end LogDetBound
