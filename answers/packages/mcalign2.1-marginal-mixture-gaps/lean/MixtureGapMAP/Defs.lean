import Mathlib

open scoped BigOperators

noncomputable section

namespace MixtureGapMAP

def tail {K : Type*} [Fintype K] (a r : K → ℝ) (n : ℕ) : ℝ :=
  ∑ k, a k * r k ^ n

def completed {K : Type*} [Fintype K] (a r : K → ℝ) (n : ℕ) : ℝ :=
  tail (fun k => a k * (1 - r k)) r n

def tilted {K : Type*} [Fintype K] (s : ℝ) (h : ℕ) (a r : K → ℝ) (n : ℕ) : ℝ :=
  s ^ (h + n) * completed a r n

def convolution (c r : ℝ) (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (m + 1), c * b u * r ^ (m - u)

def reachableHead (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - ∑ i ∈ Finset.range k, b i

def candidate (w : ℕ → ℝ) (prefixScore : ℕ → ℝ) (start finish : ℕ) : ℝ :=
  prefixScore start * w (finish - start)

def closedRun (s g : ℝ) (W : ℕ → ℝ) (k : ℕ) : ℝ :=
  g * s ^ k * W k

def endingRun (s g endProb : ℝ) (H : ℕ → ℝ) (k : ℕ) : ℝ :=
  endProb * g * s ^ k * H k

def gapScoreHankel {K : Type*} [Fintype K] (a r : K → ℝ) (order : K → ℕ) :
    Matrix K K ℝ :=
  fun i j => completed a r (order i + order j)

end MixtureGapMAP
