module
public import WernQuartets.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

def Apart {α : Type} (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

abbrev Rule (α : Type) := α → α → α → α → Prop

structure Coherent {α : Type} (R : Rule α) : Prop where
  flip : ∀ {a b c d}, Apart a b c d → R a b c d → R b a c d
  swap : ∀ {a b c d}, Apart a b c d → R a b c d → R c d a b
  thin : ∀ {a b c d}, Apart a b c d → R a b c d → ¬ R a c b d
  total : ∀ {a b c d}, Apart a b c d → R a b c d ∨ R a c b d ∨ R a d b c
  sat : ∀ {a b c d x}, Apart a b c d → x ≠ a → x ≠ b → x ≠ c → x ≠ d →
    R a b c d → R a b c x ∨ R a x c d

def resolve {n : ℕ} (Q : Profile n) : Rule (Fin n) :=
  fun a b c d => ∃ q ∈ Q, q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d

def asProfile {n : ℕ} (R : Rule (Fin n)) : Profile n :=
  {q | R (q 0) (q 1) (q 2) (q 3)}

end WernQuartets
