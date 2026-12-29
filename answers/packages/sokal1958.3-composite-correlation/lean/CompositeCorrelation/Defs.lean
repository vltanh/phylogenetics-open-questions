module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace CompositeCorrelation

def meanVar (m a : ℝ) : ℝ := (1+(m-1)*a)/m

/-- A quadratic form evaluated on its vector of block sums. -/
def meanQuad {p : ℕ} (S : Fin p → Fin p → ℝ) (z : Fin p → ℝ) : ℝ :=
  ∑ i, ∑ j, z i * S i j * z j

def blockSum {p : ℕ} (m : Fin p → ℕ) (x : (i : Fin p) → Fin (m i) → ℝ)
    (i : Fin p) : ℝ := ∑ a, x i a

/-- The decomposition of a constant-block lift into mean and contrast parts. -/
def liftQuad {p : ℕ} (m : Fin p → ℕ) (S : Fin p → Fin p → ℝ) (rho : Fin p → ℝ)
    (x : (i : Fin p) → Fin (m i) → ℝ) : ℝ :=
  meanQuad S (blockSum m x) + ∑ i, (1-rho i) *
    ∑ a, (x i a - blockSum m x i / (m i : ℝ))^2

def balanced (plus minus : ℝ) := (plus-minus)/2

end CompositeCorrelation
-- END SHARED DEFINITIONS
