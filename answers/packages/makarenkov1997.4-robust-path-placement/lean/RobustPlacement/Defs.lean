module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace RobustPlacement

/-- First coordinate is distance along the path, second is pendant length. -/
abbrev Point := ℝ × ℝ

def feasible (a b : ℝ) (p : Point) : Prop := a ≤ p.1 ∧ p.1 ≤ b ∧ 0 ≤ p.2

def onFace (a b : ℝ) (p : Point) : Prop := p.1=a ∨ p.1=b ∨ p.2=0

def blend (x y t : ℝ) : ℝ := (1-t)*x + t*y

def segment (p q : Point) (t : ℝ) : Point :=
  (blend p.1 q.1 t, blend p.2 q.2 t)

def convexCost (F : Point → ℝ) : Prop := ∀ p q t, 0 ≤ t → t ≤ 1 →
  F (segment p q t) ≤ (1-t)*F p + t*F q

def crossing (x y : ℝ) : ℝ := if y<0 then x/(x-y) else 1

def absCost {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i * |x-v i|

def squareCost {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i * (x-v i)^2

end RobustPlacement
-- END SHARED DEFINITIONS
