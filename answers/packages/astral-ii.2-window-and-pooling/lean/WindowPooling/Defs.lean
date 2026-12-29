import Mathlib

/-! Finite exact votes and window-bound expressions for astral-ii.2. -/

open scoped BigOperators

namespace WindowPooling

abbrev Vote := Fin 3
abbrev Category := Fin 4

def emission (g : Vote) (x : Category) : ℚ :=
  (if x = 0 then 93 else if x = g.succ then 17 else 9) / 128

def tally {L : ℕ} (x : Fin L → Category) (j : Vote) : ℕ :=
  ∑ s : Fin L, if x s = j.succ then 1 else 0

def winners (counts : Vote → ℕ) : Finset Vote :=
  Finset.univ.filter (fun i => ∀ j : Vote, counts j ≤ counts i)

def voteMass (counts : Vote → ℕ) (i : Vote) : ℚ :=
  if i ∈ winners counts then 1 / ((winners counts).card : ℚ) else 0

def sequenceMass {L : ℕ} (g : Vote) (x : Fin L → Category) : ℚ :=
  ∏ s : Fin L, emission g (x s)

def cleanWin (L : ℕ) : ℚ :=
  ∑ x : Fin L → Category, sequenceMass 0 x * voteMass (tally x) 0

def gamma (L : ℕ) : ℚ := (3 * cleanWin L - 1) / 2

def thirdWin (L : ℕ) : ℚ :=
  ∑ x : Fin L → Category, ∑ y : Fin L → Category,
    sequenceMass 0 x * sequenceMass 1 y * voteMass (fun j => tally x j + tally y j) 2

def poolSlope (L : ℕ) : ℚ := (2 * gamma (2 * L) + 1) / 3 - thirdWin L

def pooledProbability (A B z p q r : ℝ) : ℝ :=
  A * p ^ 2 + B * (q ^ 2 + r ^ 2) + (1 - z) * p * (1 - p) + 2 * z * q * r

noncomputable def windowError (w H rare f D : ℝ) (L : ℕ) : ℝ :=
  w * H + rare + 12 * Real.exp (-(L : ℝ) * f ^ 2 * Real.exp (-(8 * D / 3)) / 8)

end WindowPooling
