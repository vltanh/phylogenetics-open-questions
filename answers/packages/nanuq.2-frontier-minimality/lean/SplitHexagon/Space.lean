module

public import SplitHexagon.Defs

@[expose] public section
namespace SplitHexagon

/-- Hamming distance in the split coordinates. -/
def ham (x y : Node) : ℕ :=
  (List.finRange 9).countP fun c => side c x != side c y

def fiveHam (x y : FiveNode) : ℕ :=
  (List.finRange 9).countP fun c => fiveSide c x != fiveSide c y

/-- A bouquet identifies corner zero of each hexagon. -/
abbrev Word (k : ℕ) := Fin k → Node

variable {k : ℕ}

def allowed (s : Fin k → Mode) (x : Word k) : Prop :=
  (∀ i, active (s i) (x i) = true) ∧
  ∀ i, x i ≠ 0 → ∀ j, j ≠ i → x j = 0

def change (s : Fin k → Mode) (x y : Word k) : Prop :=
  allowed s x ∧ allowed s y ∧
  ∃ i, adjacent (s i) (x i) (y i) = true ∧ ∀ j, j ≠ i → x j = y j

def weight (x y : Word k) : ℕ := ∑ i, ham (x i) (y i)

inductive Travel (s : Fin k → Mode) : Word k → Word k → ℕ → Prop where
  | stop (x : Word k) (h : allowed s x) : Travel s x x 0
  | move {x y z : Word k} {m : ℕ} (a : change s x y) (b : Travel s y z m) :
      Travel s x z (m+1)

def faceCost (s : Fin k → Mode) : ℕ := ∑ i, (edges (s i)).length

abbrev fullModes (k : ℕ) := {s : Fin k → Mode // ∀ i, s i ≠ 0}

end SplitHexagon
