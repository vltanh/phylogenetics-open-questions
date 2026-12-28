module

public import CalibratedDates.Core
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open Real

def series (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ range (d+1), a j * exp (-(j:ℝ)*t)

/-- Collect the coefficients of every allowed first-pair continuation. -/
def collected {S : Type*} [Fintype S] (r : S → ℕ) (a : S → ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ s, if j ≤ r s then a s j else 0

def advance (d : ℕ) (v : ℝ) (b : ℕ → ℝ) (k : ℕ) :=
  if k = d then v - ∑ j ∈ range d, b j / ((d:ℝ)-j)
  else b k / ((d:ℝ)-k)

def backward {A : Type*} (r : A → ℕ) (next : A → List A) (v : A → ℝ) :
    ℕ → A → ℝ → ℝ
  | 0, x, t => exp (-(r x:ℝ)*t)*v x
  | n+1, x, t => exp (-(r x:ℝ)*t)*v x +
      ∫ u in (0:ℝ)..t, exp (-(r x:ℝ)*u) *
        ∑ j : Fin (next x).length, backward r next v n ((next x).get j) (t-u)

def compileEpoch {A : Type*} (r : A → ℕ) (next : A → List A) (v : A → ℝ) :
    ℕ → A → ℕ → ℝ
  | 0, x, k => if k = r x then v x else 0
  | n+1, x, k => advance (r x) (v x) (collected
      (fun j : Fin (next x).length => r ((next x).get j))
      (fun j => compileEpoch r next v n ((next x).get j))) k

end CalibratedDates
