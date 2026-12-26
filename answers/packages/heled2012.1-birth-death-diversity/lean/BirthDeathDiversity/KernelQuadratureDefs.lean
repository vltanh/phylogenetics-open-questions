module

public import BirthDeathDiversity.QuadratureDefs
public import BirthDeathDiversity.AnalyticDefs

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory
open scoped BigOperators

/-- Endpoint extension used only for quadrature. The original kernel is unchanged
on `(0,1)`, where every beta component is supported. -/
def closedLaplaceKernel (birth death s u : ℝ) : ℝ :=
  if u = 1 then (if s = 0 then 1 else 0)
  else Real.exp (-s * birthDeathQuantile birth death u)

/-- Uniform mesh; applications require `0 < m`. -/
def uniformCut (m i : ℕ) : ℝ := (i : ℝ) / (m : ℝ)

def laplaceLower (n m : ℕ) (birth death s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k *
    lowerQuadrature (rankAgeMeasure n k) (uniformCut m) m
      (closedLaplaceKernel birth death s)

def laplaceUpper (n m : ℕ) (birth death s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k *
    upperQuadrature (rankAgeMeasure n k) (uniformCut m) m
      (closedLaplaceKernel birth death s)

/-- A computable error target once the integer-beta cell masses are supplied. -/
def laplaceGridBound (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k *
    maxBinMass (rankAgeMeasure n k) (uniformCut m) m

def asdLower (n m : ℕ) (birth death N s : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 - laplaceUpper n m birth death s / (1 + s * N))

def asdUpper (n m : ℕ) (birth death N s : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 - laplaceLower n m birth death s / (1 + s * N))

end BirthDeathDiversity
