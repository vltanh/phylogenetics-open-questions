module

public import SplitTest.SiteDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {T A : Type}

def RangeScale (X : A → Table T) (s : ℝ) : Prop :=
  0 < s ∧ ∀ x a b, X x a b ∈ Set.Icc (1-2*s) 1

def ExampleMeans (p : Table T) (a b c d : T) :=
  Four a b c d ∧ p a b = 361/10000 ∧ p c d = 361/10000 ∧
    p a c = 4693/10000 ∧ p b d = 4693/10000 ∧ p a d = 4693/10000 ∧ p b c = 4693/10000

end SplitTest
