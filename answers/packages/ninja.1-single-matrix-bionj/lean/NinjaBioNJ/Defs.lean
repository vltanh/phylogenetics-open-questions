module

public import Mathlib

@[expose] public section

namespace NinjaBioNJ

open Finset
open scoped BigOperators

abbrev Matrix (n : ℕ) := Fin n → Fin n → ℚ
abbrev Row (n : ℕ) := Fin n → ℚ

def RowSum {n : ℕ} (active : Finset (Fin n)) (d : Matrix n) (a : Fin n) : ℚ :=
  ∑ k ∈ active, d a k

def OffsetVariance {n : ℕ} (d v : Matrix n) (s : Row n)
    (active : Finset (Fin n)) : Prop :=
  ∀ a ∈ active, ∀ b ∈ active, a ≠ b → v a b = d a b + s a + s b

def QScore (m d sa sb : ℚ) : ℚ := (m - 2) * d - sa - sb

def ReducedDistance (w da db la lb : ℚ) : ℚ :=
  w * (da - la) + (1 - w) * (db - lb)

def ReducedVariance (w va vb vab : ℚ) : ℚ :=
  w * va + (1 - w) * vb - w * (1 - w) * vab

def NewOffset (w sa sb la lb vab : ℚ) : ℚ :=
  w * (sa + la) + (1 - w) * (sb + lb) - w * (1 - w) * vab

def BlendWeight (m delta vab : ℚ) : ℚ :=
  if vab = 0 then 1 / 2
  else max 0 (min 1 (1 / 2 + delta / (2 * (m - 2) * vab)))

end NinjaBioNJ
