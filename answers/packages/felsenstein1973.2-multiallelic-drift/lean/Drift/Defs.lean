module
public import Mathlib

@[expose] public noncomputable section
namespace Drift
open scoped BigOperators

variable {A : Type} [Fintype A]

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def avg (p : Law A) (f : A → ℝ) : ℝ := ∑ i, p.mass i * f i

/-- Integration over ordered samples of exactly n independent gametes. -/
def iid (p : Law A) : ℕ → (List A → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg p (fun i => iid p n (fun xs => f (i :: xs)))

def linearSum (f : A → ℝ) : List A → ℝ
  | [] => 0
  | i :: xs => f i + linearSum f xs

def pairSum (d : A → A → ℝ) : List A → ℝ
  | [] => 0
  | i :: xs => linearSum (d i) xs + pairSum d xs

/-- For a symmetric genotype matrix this equals the ordered-pair average,
including diagonal pairs, over the empirical gamete frequencies. -/
def offspring (m : ℕ) (g : A → A → ℝ) (xs : List A) : ℝ :=
  (linearSum (fun i => g i i) xs + 2 * pairSum g xs) / (m : ℝ)^2

def mean (p : Law A) (g : A → A → ℝ) := avg p (fun i => avg p (g i))
def effect (p : Law A) (g : A → A → ℝ) (i : A) := avg p (g i) - mean p g
def dom (p : Law A) (g : A → A → ℝ) (i j : A) :=
  g i j - mean p g - effect p g i - effect p g j
def diag (p : Law A) (g : A → A → ℝ) := avg p (fun i => dom p g i i)
def centeredDiag (p : Law A) (g : A → A → ℝ) (i : A) := dom p g i i - diag p g
def additiveVariance (p : Law A) (g : A → A → ℝ) :=
  2 * avg p (fun i => (effect p g i)^2)
def dominanceVariance (p : Law A) (g : A → A → ℝ) :=
  avg p (fun i => avg p (fun j => (dom p g i j)^2))
def covariance (p : Law A) (g : A → A → ℝ) :=
  avg p (fun i => effect p g i * centeredDiag p g i)
def diagonalVariance (p : Law A) (g : A → A → ℝ) :=
  avg p (fun i => (centeredDiag p g i)^2)

def homo (p : Law A) (g : A → A → ℝ) := avg p (fun i => g i i)

def twoPoint [DecidableEq A] (i j : A) : Law A where
  mass k := ((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2
  nonneg k := by positivity
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    norm_num

/-- The conditional mean of an allele-pair trait, propagated backward over neutral
Wright–Fisher generations. On coalescence its two arguments use the same allele. -/
def ancestral (m : ℕ) (g : A → A → ℝ) : ℕ → A → A → ℝ
  | 0 => g
  | t+1 => fun i j => (1 - 1 / (m : ℝ)) * ancestral m g t i j +
      (1 / (m : ℝ)) * ((ancestral m g t i i + ancestral m g t j j) / 2)

def charSample (p : Law A) : ℕ → (List A → ℂ) → ℂ
  | 0, f => f []
  | n+1, f => ∑ i, (p.mass i : ℂ) * charSample p n (fun xs => f (i :: xs))

end Drift
