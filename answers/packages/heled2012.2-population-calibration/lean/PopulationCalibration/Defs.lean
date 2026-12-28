import Mathlib

/-!
Explicit integrated two-lineage kernels.  Every new theorem concerns these
finite expressions.  The competing-exponential/JC interpretation is stated
separately in the manuscript; no probability-space construction is hidden here.
-/
noncomputable section

namespace PopulationCalibration

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def avg (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

def pairAvg (p : ι → ℝ) (f : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * f i j

def rootKernel (s n : ℝ) : ℝ := 1 / (1 + s * n)

def escapeKernel (s r n : ℝ) : ℝ := r * n / (1 + (s + r) * n)

def response (p n : ι → ℝ) (s : ℝ) : ℝ :=
  avg p (fun i => rootKernel s (n i))

def firstResponse (p n : ι → ℝ) (s : ℝ) : ℝ :=
  avg p (fun i => n i * rootKernel s (n i))

def effective (p n : ι → ℝ) (s : ℝ) : ℝ :=
  firstResponse p n s / response p n s

def within (p n : ι → ℝ) (s r : ℝ) : ℝ :=
  avg p (fun i =>
    (1 - escapeKernel s r (n i)) * rootKernel s (n i) +
      escapeKernel s r (n i) * response p n s)

def between (p n : ι → ℝ) (s r : ℝ) : ℝ :=
  r / (r + s) * response p n s

def pairGap (s r a b : ℝ) : ℝ :=
  r * s * (a - b) ^ 2 /
    ((1 + (s + r) * a) * (1 + (s + r) * b) *
      (1 + s * a) * (1 + s * b))

def crossGap (s t a b : ℝ) : ℝ :=
  (a - b) ^ 2 /
    ((1 + s * a) * (1 + s * b) * (1 + t * a) * (1 + t * b))

def crossDelta (s t a b : ℝ) : ℝ :=
  a * rootKernel s a * rootKernel t b -
    a * rootKernel t a * rootKernel s b

def twoPointMean (s a b : ℝ) : ℝ :=
  (a + b + 2 * s * a * b) / (2 + s * (a + b))

def lowFamily (x : ℝ) : ℝ := (x ^ 2 + 3) / (3 * x ^ 2 + 1)

def highFamily (x : ℝ) : ℝ := (1 + 3 * x ^ 2) / (3 + x ^ 2)

end PopulationCalibration
