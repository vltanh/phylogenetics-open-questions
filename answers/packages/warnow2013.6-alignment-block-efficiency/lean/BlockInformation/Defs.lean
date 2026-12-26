module
public import Mathlib

@[expose] public section

/-! Finite JC69 experiments and local comparison constants for warnow2013.6. -/

open scoped BigOperators

namespace BlockInformation

abbrev Nucleotide := Fin 4
abbrev Pattern := Fin 4 → Nucleotide

def jc (r : ℚ) (x y : Nucleotide) : ℚ :=
  r * (if x = y then 1 else 0) + (1 - r) / 4

def leafPair (s a b : Nucleotide) : ℚ := jc (1 / 2) s a * jc (1 / 2) s b

def plusPattern (q : ℚ) (x : Pattern) : ℚ :=
  (∑ s : Nucleotide, ∑ t : Nucleotide,
      leafPair s (x 0) (x 1) * jc q s t * leafPair t (x 2) (x 3)) / 4

def relabel (x : Pattern) : Pattern :=
  fun i => if i = 1 then x 2 else if i = 2 then x 1 else x i

def minusPattern (q : ℚ) (x : Pattern) : ℚ := plusPattern q (relabel x)

def derivativeContrast (x : Pattern) : ℚ := plusPattern 0 x - minusPattern 0 x

def siteInformation : ℚ :=
  ∑ x : Pattern, (derivativeContrast x) ^ 2 / plusPattern 1 x

def splitContrast : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, -1, 0;
     1, 0, 0, -1;
     -1, 0, 0, 1;
     0, -1, 1, 0]

def gaussianInformation : ℚ :=
  (3 / 2) * Matrix.trace (splitContrast * splitContrast) / 9

def dot (a b : Nucleotide → ℚ) : ℚ := ∑ x, a x * b x

def blockScore (b : ℕ) (counts : Fin 4 → Nucleotide → ℚ) : ℚ :=
  (16 / (9 * b : ℚ)) * (dot (counts 0) (counts 1) + dot (counts 2) (counts 3)
    - dot (counts 0) (counts 2) - dot (counts 1) (counts 3))

def blockVariance (b : ℕ) : ℚ := 4 / 3 + 8 / (27 * b : ℚ)

def blockCounts {b : ℕ} (x : Fin b → Pattern) (i : Fin 4) (n : Nucleotide) : ℚ :=
  ∑ s : Fin b, if x s i = n then 1 else 0

def blockMean (b : ℕ) (p : Pattern → ℚ) : ℚ :=
  ∑ x : Fin b → Pattern, (∏ s : Fin b, p (x s)) * blockScore b (blockCounts x)

def blockSecondMoment (b : ℕ) (p : Pattern → ℚ) : ℚ :=
  ∑ x : Fin b → Pattern, (∏ s : Fin b, p (x s)) * (blockScore b (blockCounts x)) ^ 2

noncomputable def Phi (x : ℝ) : ℝ :=
  ∫ z in Set.Iic x, Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)

section
variable {α K : Type} [Fintype α] [CommRing K]

def av (p : α → K) (f : α → K) : K := ∑ x, p x * f x
def law (p : α → K) (n : ℕ) (x : Fin n → α) : K := ∏ i, p (x i)
def tot (f : α → K) {n : ℕ} (x : Fin n → α) : K := ∑ i, f (x i)

noncomputable def llr (p q : α → ℝ) (x : α) := Real.log (p x) - Real.log (q x)

/-- Excess equal-prior error over the likelihood rule, breaking ties toward the first law. -/
noncomputable def regret (p q score : α → ℝ) : ℝ :=
  (∑ x, (max (p x) (q x) - if 0 ≤ score x then p x else q x)) / 2

end

end BlockInformation
