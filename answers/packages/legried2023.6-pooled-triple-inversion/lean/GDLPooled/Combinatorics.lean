module

public import GDLPooled.ModelDefs

public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Linarith.Frontend
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace GDLPooled

@[simp] theorem pairCoeff_zero : pairCoeff 0 = 0 := rfl
@[simp] theorem pairCoeff_one : pairCoeff 1 = 0 := rfl
@[simp] theorem cherryCoeff_zero : cherryCoeff 0 = 0 := rfl
@[simp] theorem cherryCoeff_one : cherryCoeff 1 = 0 := rfl
@[simp] theorem discordCoeff_zero : discordCoeff 0 = 0 := rfl
@[simp] theorem discordCoeff_one : discordCoeff 1 = 0 := rfl

theorem pairCoeff_add (n m : ℕ) :
    pairCoeff (n + m) = pairCoeff n + pairCoeff m + 2 * n * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    change pairCoeff (n + m + 1) = pairCoeff n + pairCoeff (m + 1) + 2 * n * (m + 1)
    rw [pairCoeff, pairCoeff, ih]
    ring1

theorem cherryCoeff_add (n m : ℕ) :
    cherryCoeff (n + m) = cherryCoeff n + cherryCoeff m + pairCoeff n * m +
      pairCoeff m * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    change cherryCoeff (n + m + 1) = cherryCoeff n + cherryCoeff (m + 1) +
      pairCoeff n * (m + 1) + pairCoeff (m + 1) * n
    rw [cherryCoeff, cherryCoeff, ih, pairCoeff_add, pairCoeff]
    ring1

theorem pairCoeff_square (n : ℕ) : pairCoeff n + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairCoeff (n + 1) + (n + 1) = (n + 1) ^ 2
    rw [pairCoeff]
    calc
      _ = (pairCoeff n + n) + 2 * n + 1 := by ring1
      _ = n ^ 2 + 2 * n + 1 := by rw [ih]
      _ = _ := by ring1

theorem discordCoeff_succ (n : ℕ) :
    discordCoeff (n + 1) = discordCoeff n + n * (n + 1) := by
  unfold discordCoeff
  rw [cherryCoeff, pairCoeff]
  calc
    _ = cherryCoeff n + pairCoeff n + (pairCoeff n + n) + n := by ring1
    _ = cherryCoeff n + pairCoeff n + n ^ 2 + n := by rw [pairCoeff_square]
    _ = _ := by ring1

theorem discordCoeff_add (n m : ℕ) :
    discordCoeff (n + m) = discordCoeff n + discordCoeff m + n * m * (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change discordCoeff (n + m + 1) =
      discordCoeff n + discordCoeff (m + 1) + n * (m + 1) * (n + m + 1)
    rw [discordCoeff_succ, discordCoeff_succ, ih]
    ring1

theorem discordCoeff_cube (n : ℕ) : 3 * discordCoeff n + n = n ^ 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 3 * discordCoeff (n + 1) + (n + 1) = (n + 1) ^ 3
    rw [discordCoeff_succ]
    calc
      _ = (3 * discordCoeff n + n) + 3 * n ^ 2 + 3 * n + 1 := by ring1
      _ = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by rw [ih]
      _ = _ := by ring1

theorem cherryCoeff_cube (n : ℕ) :
    3 * cherryCoeff n + 3 * n ^ 2 = n ^ 3 + 2 * n := by
  rw [← pairCoeff_square, ← discordCoeff_cube, discordCoeff]
  ring1

theorem discordCoeff_eq_zero_iff (n : ℕ) : discordCoeff n = 0 ↔ n ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      have hpos : 0 < (n + 1) * (n + 2) := Nat.mul_pos (by omega) (by omega)
      rw [discordCoeff_succ]
      change discordCoeff (n + 1) + (n + 1) * (n + 2) = 0 ↔ n + 2 ≤ 1
      omega

end GDLPooled
