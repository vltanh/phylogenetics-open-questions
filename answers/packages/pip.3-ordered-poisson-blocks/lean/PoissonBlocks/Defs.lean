module

public import Mathlib

set_option autoImplicit false

open scoped BigOperators
@[expose] public section

namespace PoissonBlocks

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

/-- An ordered allocation gives each piece the observed segment between two cuts. -/
noncomputable def cutWeight (xs : List C) (p : Piece C)
    (start finish : Fin (xs.length + 1)) : ℝ :=
  if start ≤ finish then pieceEmission p ((xs.take finish).drop start) else 0

/-- The sum over choices of every intervening cut, with backward cuts of weight zero. -/
noncomputable def allocationWeight (xs : List C) :
    List (Piece C) → Fin (xs.length + 1) → Fin (xs.length + 1) → ℝ
  | [], start, finish => if start = finish then 1 else 0
  | p :: ps, start, finish =>
    ∑ mid, cutWeight xs p start mid * allocationWeight xs ps mid finish

noncomputable def tailMass (lambda mu length : ℝ) : ℝ :=
  lambda * (1 - Real.exp (-mu*length)) / mu

noncomputable def flow (L proposal : ℝ) (ratio : ℝ) : ℝ :=
  L * proposal * min 1 ratio

end PoissonBlocks
