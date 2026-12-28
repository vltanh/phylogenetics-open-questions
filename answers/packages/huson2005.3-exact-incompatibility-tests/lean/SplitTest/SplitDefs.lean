module

public import SplitTest.SiteDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {T I : Type}

def Groups (s : T → Bool) (a b c d : T) : Prop :=
  s a = s b ∧ s c = s d ∧ s a ≠ s c

def Crossing (s t : T → Bool) : Prop :=
  ∃ a b c d, Four a b c d ∧ Groups s a c b d ∧ Groups t a d b c

def TreeCuts (S : I → T → Bool) (q : I → ℝ) :=
  ∀ i j, q i < 1 → q j < 1 → ¬ Crossing (S i) (S j)

def WeakCuts (S : I → T → Bool) (q : I → ℝ) :=
  ∀ a b c d, Four a b c d → ∀ i j k, q i < 1 → q j < 1 → q k < 1 →
    Groups (S i) a c b d → Groups (S j) a d b c → ¬ Groups (S k) a b c d

def cutFactor (s : T → Bool) (q : ℝ) (a b : T) := if s a = s b then 1 else q

def signal [Fintype I] (S : I → T → Bool) (q : I → ℝ) : Table T :=
  fun a b => ∏ i, cutFactor (S i) (q i) a b

def channel (s : T → Bool) (q : ℝ) (a b c d : T) :=
  cutFactor s q a b * cutFactor s q c d

def Regular (q : I → ℝ) := ∀ i, q i ∈ Set.Icc 0 1

end SplitTest
