module

public import QuartetCalibration.SiteDefs

@[expose] public section
noncomputable section
namespace QuartetCalibration
open Finset

def badFactor (b : ℝ) (x : ℝ) : ℝ := if b < |x| then 16 else 1

def tailMass {X : Type*} [Fintype X] (p : X → ℝ) (f : X → ℝ) (μ b : ℝ) :=
  ∑ x, if b < |f x - μ| then p x else 0

def isMedian {l : ℕ} (v : Fin l → ℝ) (x : ℝ) : Prop :=
  l ≤ 2 * #{j | v j ≤ x} ∧ l ≤ 2 * #{j | x ≤ v j}

def mixture {C X : Type*} [Fintype C] (w : C → ℝ) (p : C → X → ℝ) (x : X) :=
  ∑ c, w c * p c x

end QuartetCalibration
