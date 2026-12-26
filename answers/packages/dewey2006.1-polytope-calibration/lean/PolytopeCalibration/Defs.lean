import Mathlib

set_option autoImplicit false

namespace PolytopeCalibration

open scoped BigOperators

def IsMass {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def mass {X : Type*} [Fintype X] (p : X → ℝ)
    (event : X → Prop) : ℝ := by
  classical
  exact ∑ x, if event x then p x else 0

def Retains {X : Type*} (p q : X → ℝ) (δ : ℝ) (x : X) : Prop :=
  δ * q x ≤ p x

noncomputable def sampleMass {X : Type*} (p : X → ℝ) {n : ℕ} (y : Fin n → X) : ℝ :=
  ∏ i, p (y i)

noncomputable def affinity {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

structure PositiveBox (d : ℕ) where
  lower : Fin d → ℝ
  upper : Fin d → ℝ
  lowerPositive : ∀ j, 0 < lower j
  ordered : ∀ j, lower j ≤ upper j

def PositiveBox.inside {d : ℕ} (b : PositiveBox d) (x : Fin d → ℝ) : Prop :=
  ∀ j, b.lower j ≤ x j ∧ x j ≤ b.upper j

def PositiveBox.corner {d : ℕ} (b : PositiveBox d) (x : Fin d → ℝ) : Prop :=
  ∀ j, x j = b.lower j ∨ x j = b.upper j

noncomputable def pathWeight {H : Type*} {d : ℕ}
    (c : H → ℝ) (counts : H → Fin d → ℕ) (x : Fin d → ℝ) (h : H) : ℝ :=
  c h * ∏ j, (x j) ^ (counts h j)

def Wins {H : Type*} [LinearOrder H] (w : H → ℝ) (h : H) : Prop :=
  (∀ g, w g ≤ w h) ∧ ∀ g, g < h → w g < w h

noncomputable def falseFraction {E H : Type*} (report : Finset E)
    (matched : H → E → Bool) (h : H) : ℝ :=
  (report.sum fun e => if matched h e then (0 : ℝ) else 1) / (report.card : ℝ)

noncomputable def regenerativeWeight {k : ℕ} (p : ℝ) (h : Fin k → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k *
    ∏ j, if h j then p else 1 - p

end PolytopeCalibration
