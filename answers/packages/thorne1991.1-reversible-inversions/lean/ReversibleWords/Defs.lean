module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace ReversibleWords
open Finset BigOperators

variable {Letter State : Type*}

def letterWeight (π : Letter → ℚ) (u : List Letter) : ℚ := (u.map π).prod

def wordWeight (c : ℚ) (π : Letter → ℚ) (u : List Letter) : ℚ :=
  (1 - c) * c ^ u.length * letterWeight π u

def reverseSymbols (flip : Letter → Letter) (u : List Letter) : List Letter :=
  u.reverse.map flip

def accept (a b : ℚ) : ℚ := min 1 (b / a)

def Balanced (ρ : State → ℚ) (q : Matrix State State ℚ) : Prop :=
  ∀ x y, ρ x * q x y = ρ y * q y x

end ReversibleWords
