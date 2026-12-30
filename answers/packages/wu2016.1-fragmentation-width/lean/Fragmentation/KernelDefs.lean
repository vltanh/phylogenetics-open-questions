module

public import Fragmentation.Defs

public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

/-- Exponential generating function of the count decrements through degree N. -/
def series (N : ℕ) (y : ℝ) (f : Counts → ℝ) (r : Counts) : ℝ :=
  ∑ d ∈ range (N + 1), y ^ d / d.factorial * coarseIter d f r

def oneTag (x y : ℝ) (a : ℕ) (f : ℕ → ℝ) : ℝ :=
  x ^ a * ∑ k ∈ range (a - 1 + 1), y ^ k / k.factorial * f (a - k)

/-- Evaluate the separated kernel at one grid point. -/
def tagged (x y : ℝ) : Counts → (Counts → ℝ) → ℝ
  | [], f => f []
  | a :: r, f => oneTag x y a (fun b => tagged x y r (fun s => f (b :: s)))

abbrev Node (N : ℕ) := Fin (N + 1)

def grid {N : ℕ} (i : Node N) : ℝ := i.val

def moments (N : ℕ) (g : ℕ → ℝ) : Node N → ℝ :=
  ((Matrix.vandermonde grid).transpose)⁻¹.mulVec (fun i : Node N => g i.val)

/-- The interpolation weights include the ordered-event factorial. -/
def coefficient (N : ℕ) (c : ℕ → ℕ → ℝ) (i j : Node N) : ℝ :=
  moments N (fun d => moments N (fun a => c a d * d.factorial) i) j

end Fragmentation
