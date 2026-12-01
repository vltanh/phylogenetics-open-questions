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

namespace RobustPlacementChallenge
open RobustPlacement

/-- Theorem 1. -/
theorem residual_split (y off h x s : ℝ) :
    (s ≤ x → h+off+|x-s|-y = (h+x)-(y-off+s)) ∧
    (x ≤ s → h+off+|x-s|-y = (h-x)-(y-off-s)) := by
  sorry

/-- Theorem 2. -/
theorem three_faces (a b : ℝ) (F : Point → ℝ) (conv : convexCost F)
    (u : Point) (best : ∀ p, F u ≤ F p) (p : Point) (hp : feasible a b p) :
    (feasible a b u ∧ F u ≤ F p) ∨
    ∃ z, feasible a b z ∧ onFace a b z ∧ F z ≤ F p := by
  sorry

/-- Theorem 2. -/
theorem clamp_min (f : ℝ → ℝ) (conv : ∀ x y t, 0 ≤ t → t ≤ 1 →
    f (blend x y t) ≤ (1-t)*f x+t*f y)
    (m l u z : ℝ) (best : ∀ x, f m ≤ f x) (hz : l ≤ z) (hu : z ≤ u) :
    f (max l (min u m)) ≤ f z := by
  sorry

/-- Theorem 2. -/
theorem independent (A B : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (mon : ∀ {a b c d}, a ≤ c → b ≤ d → g a b ≤ g c d)
    (u v : ℝ) (hu : ∀ s, A u ≤ A s) (hv : ∀ s, B v ≤ B s) (p : Point) :
    let w : Point := ((u-v)/2,(u+v)/2)
    g (A (w.2+w.1)) (B (w.2-w.1)) ≤ g (A (p.2+p.1)) (B (p.2-p.1)) := by
  sorry

/-- Theorem 2. -/
theorem aggregate_convex (A B : ℝ → ℝ)
    (ca : ∀ x y t, 0 ≤ t → t ≤ 1 → A (blend x y t) ≤ (1-t)*A x+t*A y)
    (cb : ∀ x y t, 0 ≤ t → t ≤ 1 → B (blend x y t) ≤ (1-t)*B x+t*B y) :
    convexCost (fun p => A (p.2+p.1) + B (p.2-p.1)) ∧
    convexCost (fun p => max (A (p.2+p.1)) (B (p.2-p.1))) := by
  sorry

/-- Theorem 3. -/
theorem weighted_median {n : ℕ} (w v : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (m : ℝ) (left : 2*(∑ i, if v i < m then w i else 0) ≤ ∑ i, w i)
    (right : 2*(∑ i, if m < v i then w i else 0) ≤ ∑ i, w i)
    (z : ℝ) : absCost w v m ≤ absCost w v z := by
  sorry

/-- Theorem 3. -/
theorem weighted_mean {n : ℕ} (w v : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (m : ℝ) (center : ∑ i, w i*(m-v i) = 0) (z : ℝ) :
    squareCost w v m ≤ squareCost w v z := by
  sorry

/-- Theorem 3. -/
theorem midpoint_minimax (l u z : ℝ) (lu : l ≤ u) :
    max |(l+u)/2-l| |(l+u)/2-u| ≤ max |z-l| |z-u| := by
  sorry

/-- Theorem 4. -/
theorem anchor_stability (x h x₀ h₀ L y₁ y₂ η : ℝ)
    (a : |h+x-y₁| ≤ η) (b : |h+L-x-y₂| ≤ η)
    (c : |h₀+x₀-y₁| ≤ η) (d : |h₀+L-x₀-y₂| ≤ η) :
    |x-x₀| + |h-h₀| ≤ 2*η := by
  sorry

/-- Theorem 4. -/
theorem sharp_floor (y : ℝ) : 1 ≤ max |y-3| |y-5| := by
  sorry

end RobustPlacementChallenge
