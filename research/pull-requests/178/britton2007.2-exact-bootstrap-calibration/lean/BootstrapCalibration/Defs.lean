import Mathlib

/-! Definitions shared literally with the independent Palomar challenge.
All probabilities refer to the equal-known-pendant CFN quartet experiment.
The internal fidelity is profiled over a specified compact interval. -/

namespace BootstrapCalibration

noncomputable section

def kernel (x : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + x) / 2 else (1 - x) / 2

/-- Pruning on the split 12|34, with stationary uniform root law. -/
def rawPattern (x y : ℝ) (a b c d : Bool) : ℝ :=
  (kernel x false a * kernel x false b *
      (kernel y false false * kernel x false c * kernel x false d +
       kernel y false true * kernel x true c * kernel x true d) +
   kernel x true a * kernel x true b *
      (kernel y true false * kernel x false c * kernel x false d +
       kernel y true true * kernel x true c * kernel x true d)) / 2

def pairPattern (x y : ℝ) (a b c d : Bool) : ℝ :=
  rawPattern x y a b c d + rawPattern x y (!a) (!b) (!c) (!d)

def constantBase (x : ℝ) : ℝ := (1 + 6 * x^2 + x^4) / 8
def splitBase (x : ℝ) : ℝ := (1 - x^2)^2 / 8
def singletonBase (x : ℝ) : ℝ := (1 - x^4) / 8
def shift (x y : ℝ) : ℝ := x^2 * (1 - y) / 2
def contrast (x y : ℝ) : ℝ := 1 + shift x y / splitBase x

/-- The part of the log likelihood depending on the internal edge. -/
def logObjective (a b : ℝ) (c k : ℝ) (z : ℝ) : ℝ :=
  c * Real.log (a - z) + k * Real.log (b + z)

def derivativeNumerator (a b c k z : ℝ) : ℝ :=
  a * k - b * c - (c + k) * z

def profilePoint (a b h c k : ℝ) : ℝ :=
  if a * k - b * c ≤ 0 then 0
  else if h * (c + k) ≤ a * k - b * c then h
  else (a * k - b * c) / (c + k)

/-- Profile after removing all factors common to the three topologies. -/
def profileLog (a b h c k : ℝ) : ℝ :=
  logObjective a b c k (profilePoint a b h c k) - k * Real.log b

/-- Informative-only likelihoods, with the common complement-pair factor included. -/
def likelihood0 (b r : ℝ) (i j k : ℕ) : ℝ := (b*r)^i * b^j * b^k
def likelihood1 (b r : ℝ) (i j k : ℕ) : ℝ := b^i * (b*r)^j * b^k
def likelihood2 (b r : ℝ) (i j k : ℕ) : ℝ := b^i * b^j * (b*r)^k

/-- Relative profiled likelihood of topology 0 on informative-only data. -/
def relativeProfile (r : ℝ) (i j k : ℕ) : ℝ :=
  r^i / (r^i + r^j + r^k)

/-- A uniformly broken maximum-count tie. -/
def vote0 (i j k : ℕ) : ℝ :=
  if j ≤ i ∧ k ≤ i then
    1 / (1 + (if j = i then 1 else 0) + (if k = i then 1 else 0))
  else 0

/-- Exact iid resampling, by conditioning on the next resampled split class.
This is a finite probability recursion, not a Monte Carlo estimate. -/
def bootstrapRec (p q s : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, i, j, k => vote0 i j k
  | n+1, i, j, k =>
      p * bootstrapRec p q s n (i+1) j k +
      q * bootstrapRec p q s n i (j+1) k +
      s * bootstrapRec p q s n i j (k+1)

def informativeBootstrap (i j k : ℕ) : ℝ :=
  bootstrapRec ((i:ℝ)/(i+j+k)) ((j:ℝ)/(i+j+k)) ((k:ℝ)/(i+j+k))
    (i+j+k) 0 0 0

def twoThirdsBootstrap (m : ℕ) : ℝ :=
  bootstrapRec (2/3) (1/3) 0 (3*m) 0 0 0

/-- The classical binomial iid-resampling law when only split classes 0 and 1 occur. -/
def binomialWeight (n j : ℕ) (p : ℝ) : ℝ :=
  (n.choose j : ℝ) * p^j * (1-p)^(n-j)

def binaryFailure (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), binomialWeight n j p * (1-vote0 j (n-j) 0)

end
end BootstrapCalibration
