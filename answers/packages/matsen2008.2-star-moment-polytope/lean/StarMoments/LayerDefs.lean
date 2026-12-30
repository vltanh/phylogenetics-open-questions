module

public import StarMoments.StarDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

/-- The alternating sum is zero at each odd set. Normalization is optional. -/
def parityRows (p : Profile n) : Prop :=
  ∀ A, ¬ Even A.card → pair p (column A) = 0

/-- The sum of monomials with a specified core and a free set of size k. -/
def level (R U : Subsets n) (k : ℕ) (X : Subsets n) : ℝ :=
  if R ⊆ X then ((U ∩ X).card.choose k : ℝ) else 0

def penalty (k : ℕ) : ℝ := ((k+2).choose k : ℝ)
def surplus (k : ℕ) : ℝ := penalty k * ((k+4).choose (k+2) : ℝ)
def bridge (k : ℕ) : ℝ := 2 * ((k+3).choose k : ℝ)

/-- The signed part of a row at one level of the subset construction. -/
def tier (R U : Subsets n) (k : ℕ) (X : Subsets n) : ℝ :=
  level R U k X - penalty k * level R U (k+2) X + surplus k * level R U (k+4) X

/-- Combine successive levels. -/
def attach (R U : Subsets n) (k : ℕ) (p : Profile n) (X : Subsets n) : ℝ :=
  tier R U k X + bridge k * p X

/-- At each free set of the last size, remove a chosen point of the core. -/
def lastRow (R U : Subsets n) (h : ℕ) (a : Subsets n → Fin n) (X : Subsets n) : ℝ :=
  ∑ T ∈ U.powersetCard h, contains X (R.erase (a T) ∪ T)

def baseLayer (R U : Subsets n) (k : ℕ) (p : Profile n) : Prop :=
  (∀ X, 0 ≤ p X) ∧ parityRows p ∧
  (∀ X, (U ∩ X).card < k → p X = 0) ∧
  (∀ X, (U ∩ X).card = k → p X = if R ⊆ X then 1 else 0)

def supportedOn (D : Subsets n) (q p : Profile n) : Prop :=
  ∀ X ⊆ D, 0 < q X → 0 < p X

def hitsLayer (R U : Subsets n) (k : ℕ) (q : Profile n) : Prop :=
  ∀ T ∈ U.powersetCard k, 0 < q (R ∪ T)

/-- Entry conditions for a row whose first nonzero level depends on the free set. -/
def tipLayer (R U : Subsets n) (h : ℕ) (a : Subsets n → Fin n) (p : Profile n) : Prop :=
  (∀ X, 0 ≤ p X) ∧ parityRows p ∧
  (∀ X, (U ∩ X).card < h → p X = 0) ∧
  (∀ X, (U ∩ X).card = h → p X = if R.erase (a (U ∩ X)) ⊆ X then 1 else 0)

/-- A nonnegative balanced row with a prescribed first level.
Two assignments agree on the indexed sets whenever a common row
hits that level inside both supports. -/
def distinguishes (R U C : Subsets n) (k h : ℕ)
    (p : (Subsets n → Fin n) → Profile n) : Prop :=
  (∀ a, (∀ T, a T ∈ C) → baseLayer R U k (p a)) ∧
  ∀ a b, (∀ T, a T ∈ C) → (∀ T, b T ∈ C) →
    ∀ q : Profile n, (∀ X, 0 ≤ q X) → parityRows q →
      supportedOn (R ∪ U) q (p a) → supportedOn (R ∪ U) q (p b) →
      hitsLayer R U k q → ∀ T ∈ U.powersetCard h, a T = b T

end StarMoments
