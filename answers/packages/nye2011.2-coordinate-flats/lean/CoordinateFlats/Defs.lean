import Mathlib

noncomputable section
namespace CoordinateFlats

/-- Quadratic squared-distance objective for a proposed spider-center ray. -/
def centerCost (Q W b z : ℝ) : ℝ := Q + W*z^2 - 2*b*z

/-- Optimal value after folding the first moment at the spine. -/
def centerBaseline (Q W d : ℝ) : ℝ := Q - d^2/W

/-- Ideal loss of a complete two-ray spider line. -/
def pairLoss (Q Si Sj : ℝ) : ℝ := Q - Si - Sj

/-- Improvement over a Fréchet-center baseline from choosing a two-ray line. -/
def pairGain (Si Sj W d : ℝ) : ℝ := Si + Sj - d^2/W

/-- Moment-reduced loss of a coordinate flat. This matches the geometric
loss after projection, proved geometrically in the paper. -/
def flatLoss {m : ℕ} (F G : Fin m → ℝ) (I : Finset (Fin m)) : ℝ :=
  (∑ h, F h) - ∑ h ∈ I, G h

/-- Selecting a single factor at its best eligible pair gives a net improvement. -/
def selectedGain (Si Sj d : ℝ) : ℝ := Si + Sj - d^2

end CoordinateFlats
