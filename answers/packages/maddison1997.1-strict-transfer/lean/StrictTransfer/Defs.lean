module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace StrictTransfer
open Finset

/-- Edges are indexed by their lower ends. Smaller vertices are younger. -/
abbrev Word (V : Type*) (k : ℕ) := Fin k → V × V

variable {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k)

def Touch (i : Fin k) (x : V) := x = (w i).1 ∨ x = (w i).2

/-- A gap is the number of transfers strictly before a vertex, going backwards. -/
def Calendar (gap : V → ℕ) : Prop :=
  (∀ x, gap x ≤ k) ∧ Monotone gap ∧
    ∀ i x, Touch w i x → gap x ≤ i.val ∧ ∀ y, x < y → i.val < gap y

def Ordered : Prop :=
  ∀ i j, i ≤ j → ∀ x y, Touch w i x → Touch w j y → ¬ y < x

def Proper (root : V) : Prop :=
  ∀ i, (w i).1 ≠ root ∧ (w i).2 ≠ root ∧ (w i).1 ≠ (w i).2

variable [DecidableLT V]

def threshold (x : V) (i : Fin k) : ℕ :=
  if (w i).1 < x ∨ (w i).2 < x then i.val+1 else 0

def firstGap (x : V) := univ.sup (threshold w x)

/-- The ancestors of each vertex lie on a chain. -/
def TreeOrder (V : Type*) [PartialOrder V] : Prop :=
  ∀ a b c : V, a ≤ b → a ≤ c → b ≤ c ∨ c ≤ b

end StrictTransfer
