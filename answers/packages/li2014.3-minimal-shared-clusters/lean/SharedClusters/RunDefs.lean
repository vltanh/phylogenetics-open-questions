module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.ByContra

@[expose] public section
namespace SharedClusters.UniformLength

variable {α : Type*}

def Terminal (R : α → α → Prop) (a : α) : Prop :=
  ∀ b, ¬ R a b

def TerminalRun (R : α → α → Prop) : α → ℕ → Prop
  | a, 0 => Terminal R a
  | a, n + 1 => ∃ b, R a b ∧ TerminalRun R b n

def Steps (R : α → α → Prop) : α → α → ℕ → Prop
  | a, b, 0 => a = b
  | a, c, n + 1 => ∃ b, R a b ∧ Steps R b c n

def StrongDiamond (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → b = c ∨ ∃ d, R b d ∧ R c d

end SharedClusters.UniformLength
