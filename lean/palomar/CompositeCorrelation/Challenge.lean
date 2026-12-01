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

namespace CompositeCorrelationChallenge
open CompositeCorrelation

/-- Theorem 1. -/
theorem diagonal_identity (m a : ℝ) (hm : 0 < m) :
    m * meanVar m a = 1+(m-1)*a := by
  sorry

/-- Theorem 1. -/
theorem lift_psd {p : ℕ} (m : Fin p → ℕ) (hm : ∀ i, 0 < m i)
    (S : Fin p → Fin p → ℝ) (rho : Fin p → ℝ) (hr : ∀ i, rho i ≤ 1) :
    (∀ x, 0 ≤ liftQuad m S rho x) ↔ ∀ z, 0 ≤ meanQuad S z := by
  sorry

/-- Theorem 2. -/
theorem signed_arc (pi mi pj mj upper : ℝ)
    (first : pi-mj ≤ upper) (second : pj-mi ≤ upper) :
    balanced pi mi + balanced pj mj ≤ upper := by
  sorry

/-- Theorem 2. -/
theorem signed_converse (xi xj upper : ℝ) :
    xi+xj ≤ upper ↔ xi-(-xj) ≤ upper ∧ xj-(-xi) ≤ upper := by
  sorry

/-- Theorem 3. -/
theorem envelope (num denom floor cap : ℝ) (den : 0 < denom) (positive : 0 < floor)
    (small : floor ≤ denom) (cross : num ≤ cap) (hc : 0 ≤ cap)
    (gram : num/denom ≤ 1) : num/denom ≤ min 1 (cap/floor) := by
  sorry

/-- Theorem 3. -/
theorem threshold_gain (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d) :
    (r-d)/r-r ≤ 1-2*Real.sqrt d := by
  sorry

/-- Theorem 3. -/
theorem equal_threshold (t : ℝ) (ht : 0 < t) :
    (t-t^2)/t-t = 1-2*t := by
  sorry

/-- Theorem 4. -/
theorem height_lower (parent child fp fc e : ℝ) (order : fp ≤ fc)
    (hp : parent-e ≤ fp) (hc : fc ≤ child+e) : parent-child ≤ 2*e := by
  sorry

/-- Theorem 4. -/
theorem height_candidate (peak y e : ℝ) (he : 0 ≤ e) (major : y ≤ peak)
    (spread : peak-y ≤ 2*e) : |(peak-e)-y| ≤ e := by
  sorry

end CompositeCorrelationChallenge
