import Mathlib

/-! Independent statements for the Partial result on evans2000.7.
Only this Challenge contains intentional theorem placeholders. It imports no
proof module. The Solution is intended to be checked against these statements.
This draft has not been compiled or kernel-checked.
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

namespace MTP2InformationChallenge
open MTP2Information

theorem law_structure (n : ℕ) :
    (∑ w : Word (n + 1), mass (n + 1) w) = 1 ∧
    (∀ w : Word (n + 1), 0 < mass (n + 1) w) ∧
    MTP2 (n + 1) (mass (n + 1)) ∧
    (∀ (e : Equiv.Perm (Fin (n + 1))) (w : Word (n + 1)),
      mass (n + 1) (w ∘ e) = mass (n + 1) w) ∧
    (∀ w : Word (n + 1), mass (n + 1) (flip w) = mass (n + 1) w) := by
  sorry

theorem information_profiles (m : ℕ) :
    jointInfo (m + 1) = informationConstant / denom (m + 1) ∧
    singleInfo m = binaryInfo (1 / denom (m + 1)) ∧
    allSinglesInfo m = (m + 1 : ℝ) * singleInfo m ∧
    0 < singleInfo m := by
  sorry

theorem four_bit_gap :
    jointInfo 3 - 3 * singleInfo 2 =
      (51 * Real.log 3 - 46 * Real.log 2 - 15 * Real.log 5) / 9 := by
  sorry

theorem four_bit_obstruction :
    MTP2 4 (mass 4) ∧
    (∑ w : Word 4, mass 4 w) = 1 ∧
    (∀ w : Word 4, 0 < mass 4 w) ∧
    allSinglesInfo 2 < jointInfo 3 := by
  sorry

theorem exponential_amplification (m : ℕ) :
    amplification m * allSinglesInfo m ≤ jointInfo (m + 1) := by
  sorry

theorem no_uniform_constant (K : ℕ) :
    ∃ m : ℕ, (K : ℝ) * allSinglesInfo m < jointInfo (m + 1) := by
  sorry

end MTP2InformationChallenge
