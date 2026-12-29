module

public import QuartetCalibration.Defs

@[expose] public section
noncomputable section
namespace QuartetCalibration
open Finset

def IsLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def productMass {X : Type*} {n : ℕ} (p : X → ℝ) (x : Fin n → X) := ∏ i, p (x i)

def blockMean {X : Type*} {n : ℕ} (g : X → ℝ) (x : Fin n → X) := (∑ i, g (x i)) / n

def prefixTerm {X : Type*} {m : ℕ} (g : X → ℝ) (x : Fin m → X) (k : Fin m) :=
  ∏ i ∈ Iic k, g (x i)

def distanceSample {X : Type*} {m : ℕ} (g : X → ℝ) (x : Fin m → X) :=
  ∑ k : Fin m, prefixTerm g x k / (k.val + (1:ℝ))

def truncated (m : ℕ) (z : ℝ) := ∑ i ∈ range m, z^(i+1)/((i:ℝ)+1)

def tailBound (m : ℕ) (q : ℝ) := q^(m+1)/(1-q)

end QuartetCalibration
