module
public import RelativeBlocks.LimitDefs

@[expose] public noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
namespace RelativeBlocks

def gridPower (j : ℕ) : ℕ := 2 ^ (49 * j / 100)

def binsFor (m : ℕ) := gridPower (Nat.log 2 m)

def gridSet (d k : ℕ) : Finset ℕ :=
  (Icc (Nat.log 2 k - d) (Nat.log 2 k + d)).image gridPower

def gridUpper (d k : ℕ) : ℝ :=
  ((2:ℝ)^d * k) ^ (49/100:ℝ)

def driftRadius (k : ℕ) : ℝ := (k:ℝ) ^ (101/200:ℝ)

def partialLength {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, X i ω

def stoppedSlope {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :=
  if ∀ i ∈ range (n+1), |partialLength X i ω| ≤ r
    then 2 * partialLength X n ω else (0:ℝ)

def squareBound {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, (stoppedSlope X r i ω * X i ω + (X i ω)^2)

end RelativeBlocks
