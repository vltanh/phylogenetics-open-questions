import Mathlib

/-! Definitions shared literally with the independent Palomar Challenge.

All information is Shannon mutual information with natural logarithms. The
finite-sum definition is used directly; no information inequality is assumed.
`atom m` is the joint law of one bit and the remaining `m` bits. `single m` is
the actual first-coordinate marginal of `atom (m+1)`, obtained by summation.
-/

noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace MTP2Information

abbrev Bit := Fin 2
abbrev Word (n : ℕ) := Fin n → Bit

def const (n : ℕ) (b : Bit) : Word n := fun _ => b

def denom (m : ℕ) : ℝ := 2 ^ m + 1

/-- Weight two at the two constant words, and one at every other word.
The two indicators are distinct as soon as `n > 0`. -/
def mass (n : ℕ) (w : Word n) : ℝ :=
  (1 + (if w = const n 0 then 1 else 0) +
    (if w = const n 1 then 1 else 0)) / (2 ^ n + 2)

/-- The same law, with the first coordinate separated from the remaining ones. -/
def atom (m : ℕ) (b : Bit) (w : Word m) : ℝ :=
  (1 + if w = const m b then 1 else 0) / (2 * denom m)

def row {A B : Type*} [Fintype B] (p : A → B → ℝ) (a : A) : ℝ :=
  ∑ b, p a b

def col {A B : Type*} [Fintype A] (p : A → B → ℝ) (b : B) : ℝ :=
  ∑ a, p a b

def information {A B : Type*} [Fintype A] [Fintype B]
    (p : A → B → ℝ) : ℝ :=
  ∑ a, ∑ b, p a b * Real.log (p a b / (row p a * col p b))

/-- The first observation bit, with the other `m` observation bits summed out. -/
def single (m : ℕ) (a b : Bit) : ℝ :=
  ∑ w : Word m, atom (m + 1) a (Fin.cons b w)

/-- Marginal of the root and an arbitrary observation coordinate. -/
def coordinateSingle (m : ℕ) (j : Fin (m + 1)) (a b : Bit) : ℝ :=
  ∑ w : Word (m + 1), if w j = b then atom (m + 1) a w else 0

def jointInfo (m : ℕ) : ℝ := information (atom m)
def singleInfo (m : ℕ) : ℝ := information (single m)
def allSinglesInfo (m : ℕ) : ℝ :=
  ∑ j : Fin (m + 1), information (coordinateSingle m j)

def binaryInfo (t : ℝ) : ℝ :=
  ((1 + t) / 2) * Real.log (1 + t) +
    ((1 - t) / 2) * Real.log (1 - t)

def informationConstant : ℝ := Real.log (32 / 27 : ℝ)

/-- Coordinatewise lattice positivity. -/
def MTP2 (n : ℕ) (p : Word n → ℝ) : Prop :=
  ∀ u v, p u * p v ≤ p (u ⊓ v) * p (u ⊔ v)

def flipBit (b : Bit) : Bit := if b = 0 then 1 else 0
def flip {n : ℕ} (w : Word n) : Word n := fun i => flipBit (w i)

def amplification (m : ℕ) : ℝ :=
  (5 / 32 : ℝ) * denom (m + 1) / (m + 1 : ℝ)

end MTP2Information
-- END SHARED DEFINITIONS
