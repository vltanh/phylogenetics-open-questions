module

public import Mathlib

public section

open scoped BigOperators

namespace FourPointSNR

abbrev StatePattern := Fin 4 → Fin 4
abbrev Gap := ℤ × ℤ

def mismatch (p : StatePattern) (i j : Fin 4) : ℤ :=
  if p i = p j then 0 else 1

def siteGap (p : StatePattern) : Gap :=
  let same := mismatch p 0 1 + mismatch p 2 3
  (mismatch p 0 2 + mismatch p 1 3 - same,
   mismatch p 0 3 + mismatch p 1 2 - same)

def gapSupport : Finset Gap :=
  {(-2,0), (-1,0), (0,-2), (0,-1), (0,0), (1,1), (2,2)}

def gapOne (x : Fin 6 → ℝ) : ℝ := x 1 + x 4 - x 0 - x 5
def gapTwo (x : Fin 6 → ℝ) : ℝ := x 2 + x 3 - x 0 - x 5

-- Pair order is ab, ac, ad, bc, bd, cd.
def winsStrictly (x : Fin 6 → ℝ) : Prop :=
  x 0 + x 5 < x 1 + x 4 ∧ x 0 + x 5 < x 2 + x 3

def weightedMean {I : Type*} [Fintype I] (w : I → ℝ) (f : I → ℝ) : ℝ :=
  ∑ u, w u * f u

def weightedCov {I : Type*} [Fintype I] (w : I → ℝ) (f g : I → ℝ) : ℝ :=
  ∑ u, w u * (f u - weightedMean w f) * (g u - weightedMean w g)

def linearCombination (a x : Fin 6 → ℝ) : ℝ :=
  ∑ i, a i * x i

end FourPointSNR
