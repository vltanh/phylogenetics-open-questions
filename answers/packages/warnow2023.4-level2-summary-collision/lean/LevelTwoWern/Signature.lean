module
public import LevelTwoWern.Cases
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical


def mates (a b : Fin 6) : Prop := a.val / 2 = b.val / 2

def twoArms (a b c d : Fin 6) : Prop :=
  (mates a b ∧ mates c d) ∨ (mates a c ∧ mates b d) ∨ (mates a d ∧ mates b c)

def forbidden (a b c d : Fin 6) : Prop :=
  a.val % 2 ≠ b.val % 2 ∧ ((mates a c ∧ mates b d) ∨ (mates a d ∧ mates b c))

end LevelTwoWern
