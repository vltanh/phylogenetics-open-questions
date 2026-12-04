import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace PoissonBlocksChallenge

inductive Piece (C : Type) where
  | cell (mass : ℝ) (markIntensity : C → ℝ)
  | atom (extinction : ℝ) (markProbability : C → ℝ)

variable {C : Type}

noncomputable def cellEmission (m : ℝ) (weights : C → ℝ) (xs : List C) : ℝ :=
  Real.exp (-m) * (xs.map weights).prod / (Nat.factorial xs.length : ℝ)

noncomputable def pieceEmission (p : Piece C) (xs : List C) : ℝ :=
  match p, xs with
  | .cell m w, _ => cellEmission m w xs
  | .atom ext _, [] => ext
  | .atom _ w, [c] => w c
  | .atom _ _, _ :: _ :: _ => 0

noncomputable def explicitEmission (pieces : List (Piece C)) (xs : List C) : ℝ :=
  match pieces with
  | [] => if xs.isEmpty then 1 else 0
  | p :: ps =>
    ∑ k ∈ Finset.range (xs.length+1),
      pieceEmission p (xs.take k) * explicitEmission ps (xs.drop k)

noncomputable def update (xs : List C) (D : ℕ → ℝ)
    (piece : Piece C) (i : ℕ) : ℝ :=
  match piece with
  | .cell mass weights =>
    Real.exp (-mass) * ∑ t ∈ Finset.range (i+1),
      D t * (((xs.take i).drop t).map weights).prod / (Nat.factorial (i-t) : ℝ)
  | .atom ext weights =>
    ext*D i + (match i with
      | 0 => 0
      | j+1 => (match xs[j]? with
        | none => 0
        | some c => weights c * D j))

noncomputable def forward (pieces : List (Piece C)) (xs : List C) : ℝ :=
  (pieces.foldl (update xs) (fun i => if i = 0 then 1 else 0)) xs.length

noncomputable def tailMass (lambda mu length : ℝ) : ℝ :=
  lambda * (1 - Real.exp (-mu*length)) / mu

noncomputable def flow (L proposal : ℝ) (ratio : ℝ) : ℝ :=
  L * proposal * min 1 ratio


/-- A spatial interval removes a contiguous subsequence in the coordinate order. -/
theorem interval_contiguous {n : ℕ} (x : Fin n → ℝ) (order : Monotone x)
    (lo hi : ℝ) (i j k : Fin n) (ij : i ≤ j) (jk : j ≤ k)
    (first : lo < x i) (last : x k < hi) :
    lo < x j ∧ x j < hi := by
  sorry

/-- The forward calculation equals the sum over all consecutive allocations. -/
theorem ordered_forward {C : Type} (pieces : List (Piece C)) (xs : List C) :
    forward pieces xs = explicitEmission pieces xs := by
  sorry

/-- With one cell there is the original ordered Poisson factorial likelihood. -/
theorem single_cell_likelihood {C : Type} (mass : ℝ) (intensity : C → ℝ)
    (xs : List C) :
    forward [.cell mass intensity] xs =
      Real.exp (-mass) * (xs.map intensity).prod / (Nat.factorial xs.length : ℝ) := by
  sorry

/-- The point-birth weight is the integral of survival over the last eligible interval. -/
theorem tail_mass_integrated (lambda mu length : ℝ)
    (positiveDeath : 0 < mu) (nonnegativeLength : 0 ≤ length) :
    (∫ t in (0:ℝ)..length, lambda * Real.exp (-mu*t)) =
      tailMass lambda mu length := by
  sorry

/-- A prior-reversible proposal takes only the likelihood ratio at an event move. -/
theorem prior_acceptance_balance (pxy pyx priorx priory lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly)
    (priorBalance : priorx*pxy = priory*pyx) :
    priorx * flow lx pxy (ly/lx) = priory * flow ly pyx (lx/ly) := by
  sorry

/-- Uniform elementary alignment moves require the forward/reverse count ratio. -/
theorem alignment_acceptance_balance (dx dy : ℕ) (lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly) (moveX : 0 < dx) (moveY : 0 < dy) :
    flow lx (1/(dx : ℝ)) (ly/lx*((dx : ℝ)/dy)) =
      flow ly (1/(dy : ℝ)) (lx/ly*((dy : ℝ)/dx)) := by
  sorry

end PoissonBlocksChallenge
