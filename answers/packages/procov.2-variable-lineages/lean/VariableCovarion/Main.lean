module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public noncomputable section

open Finset Matrix
open scoped BigOperators

namespace VariableCovarion

abbrev RM (A : Type) := Matrix A A ℝ

variable {H A : Type} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]

def stochastic {U : Type} [Fintype U] (m : RM U) : Prop :=
  (∀ i j, 0 ≤ m i j) ∧ ∀ i, ∑ j, m i j = 1

def generator {U : Type} [Fintype U] (m : RM U) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ m i j) ∧ ∀ i, ∑ j, m i j = 0

def probabilityRow {U : Type} [Fintype U] (v : U → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

def switchLift (s : RM H) : RM (H × A) :=
  fun i j => if i.2 = j.2 then s i.1 j.1 else 0

def jointGenerator (s : RM H) (d : H → ℝ) (r : RM A) : RM (H × A) :=
  fun i j => switchLift s i j + (if i.1 = j.1 then d i.1 * r i.2 j.2 else 0)

def eligibility (active : Finset H) (h : H → ℝ) : ℝ := ∑ i ∈ active, h i

def membershipPulse (active : Finset H) (inactive : H) (renewal : H → ℝ)
    (on off : ℝ) : RM H :=
  fun i j => if i ∈ active then
    (if i = j then 1-off else 0) + (if j = inactive then off else 0)
  else (if i = j then 1-on else 0) + on * renewal j

def redraw (intensity : ℝ) (rho : H → ℝ) : RM H :=
  fun i j => intensity * (rho j - if i = j then 1 else 0)

def forgetSymbol : Matrix (H × A) H ℝ :=
  fun i j => if i.1 = j then 1 else 0

end VariableCovarion
