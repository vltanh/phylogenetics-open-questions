module

public import SplitTest.SplitDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {T I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def weight (r : ℝ) (z : G) : ℝ :=
  (if z = 0 then r else 0) + (1-r) / Fintype.card G

def agree (a b : G) : ℝ :=
  if a = b then 1 else -(1 / ((Fintype.card G : ℝ) - 1))

def mutations (G : Type) [Fintype G] [AddCommGroup G] (q : I → ℝ) (x : I → G) :=
  ∏ i, weight (q i) (x i)

def spread (S : I → T → Bool) (J : Finset I) (x : I → G) (a : T) :=
  ∑ i ∈ J, if S i a then x i else 0

def scores (G : Type) [Fintype G] [AddCommGroup G] (S : I → T → Bool) (x : I → G) : Table T :=
  fun a b => agree (spread S univ x a) (spread S univ x b)

end SplitTest
