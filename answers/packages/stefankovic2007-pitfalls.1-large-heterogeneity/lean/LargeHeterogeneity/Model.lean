import Mathlib

open scoped BigOperators

namespace LargeHeterogeneity

abbrev Params := Fin 5 → ℝ
abbrev Word (k : ℕ) := Fin 4 → Fin k

def physical (f : Params) : Prop := ∀ i, f i ∈ Set.Icc (0 : ℝ) 1

def side (split : Fin 3) (i : Fin 4) : Bool :=
  decide (i = 0 ∨ i.val = split.val + 1)

noncomputable def transition (k : ℕ) (f : ℝ) (a b : Fin k) : ℝ :=
  (1 - f) / k + if a = b then f else 0

noncomputable def homogeneous (split : Fin 3) (f : Params) (y : Word k) : ℝ :=
  (∑ a : Fin k, ∑ b : Fin k,
    transition k (f 4) a b *
      ∏ i : Fin 4, transition k (f (Fin.castLT i (by omega)))
        (if side split i then a else b) (y i)) / k

def patternSign (i : Fin 5) : ℝ := if i = 0 ∨ i = 3 then 1 else -1

noncomputable def data (k : ℕ) (C x α : ℝ) (y : Word k) : ℝ :=
  let plus : Params := fun i => if i = 4 then 1 - k * α else 1 - k * (C + x * patternSign i)
  let minus : Params := fun i => if i = 4 then 1 - k * α else 1 - k * (C - x * patternSign i)
  (homogeneous 0 plus y + homogeneous 0 minus y) / 2

def admissible (k : ℕ) (C x α : ℝ) : Prop :=
  0 < C ∧ C < 1 / (k : ℝ) ∧ 0 < x ∧ x < min C (1 / (k : ℝ) - C) ∧
    0 < α ∧ α < 1 / (k : ℝ)

noncomputable def logScore (D Q : Word k → ℝ) : EReal :=
  if ∃ y, 0 < D y ∧ Q y ≤ 0 then ⊥
  else ((∑ y, D y * Real.log (Q y)) : ℝ)

noncomputable def profile (D : Word k → ℝ) (split : Fin 3) : EReal :=
  sSup {s | ∃ f, physical f ∧ s = logScore D (homogeneous split f)}

noncomputable def binaryGain (v : ℝ) : ℝ :=
  ((1 + v) * Real.log (1 + v) + (1 - v) * Real.log (1 - v)) / 2

def cornerCount (y : Word 4) : ℕ :=
  (if y 0 = y 3 then 1 else 0) + (if y 1 = y 2 then 1 else 0)

noncomputable def cornerData (y : Word 4) : ℝ := cornerCount y / (128 : ℝ)

noncomputable def jcCornerProduct (f : Params) : ℝ :=
  ∏ y : Word 4, homogeneous 0 f y ^ cornerCount y

def jcWeight (C x α : ℝ) : ℝ :=
  (1 - 4 * α) * (1 - 4 * (C - x)) ^ 2 * (4 * (C + x)) ^ 2

def wrongWins (D : Word k → ℝ) : Prop :=
  profile D 0 < profile D 2 ∧ profile D 1 < profile D 2

end LargeHeterogeneity
