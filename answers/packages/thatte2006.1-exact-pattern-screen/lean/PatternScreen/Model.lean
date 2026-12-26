module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace PatternScreen
open scoped BigOperators

noncomputable def restrictedMass {H J : Type*} [DecidableEq J]
    (mass : H → ℝ) (projection : H → J) (pattern : J) : ℝ :=
  ∑' h, if projection h = pattern then mass h else 0

def convolve (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

def convolvePower (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => convolve f (convolvePower f n)

def tail (c : ℝ) (n : ℕ) : ℝ :=
  (1 - c) * c ^ n

def deadFamily (c d f : ℝ) : ℕ → ℝ
  | 0 => d
  | n + 1 => f * tail c n

def blockFormula (c d f : ℝ) (a b : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min a b + 1),
    (a.choose j : ℝ) * (b.choose j : ℝ) * d ^ (a - j) *
      f ^ j * (1 - c) ^ (j + 1) * c ^ (b - j)

def pairPattern (rho alpha c d f : ℝ) (gaps : List (ℕ × ℕ)) : ℝ :=
  let k := gaps.length - 1
  let n := k + (gaps.map Prod.fst).sum
  (1 - rho) * rho ^ n * alpha ^ k *
    (gaps.map (fun ab => blockFormula c d f ab.1 ab.2)).prod

def acceptThreshold (scale mass : ℝ) : ℝ :=
  min 1 (scale * mass)

def screenedAccept (u scale actual : ℝ) (bounds : List ℝ) : Prop :=
  (∀ b ∈ bounds, u < acceptThreshold scale b) ∧
    u < acceptThreshold scale actual

end PatternScreen
