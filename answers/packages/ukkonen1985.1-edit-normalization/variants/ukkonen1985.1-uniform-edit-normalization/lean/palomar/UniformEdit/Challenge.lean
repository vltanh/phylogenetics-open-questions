-- BEGIN COPIED DEFINITIONS
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace UniformEdit

structure Costs where
  insert : ℝ
  delete : ℝ
  substitute : ℝ
  transpose : ℝ

def Costs.Nonnegative (w : Costs) : Prop :=
  0 ≤ w.insert ∧ 0 ≤ w.delete ∧ 0 ≤ w.substitute ∧ 0 ≤ w.transpose

/-- Ordinary left-to-right alignment, with its exact cost. Redundant
self-substitutions and zero-cost edits are permitted. -/
inductive Alignment {α : Type*} (w : Costs) : List α → List α → ℝ → Prop
  | nil : Alignment w [] [] 0
  | keep (a : α) (h : Alignment w x y c) : Alignment w (a :: x) (a :: y) c
  | delete (a : α) (h : Alignment w x y c) : Alignment w (a :: x) y (w.delete + c)
  | insert (a : α) (h : Alignment w x y c) : Alignment w x (a :: y) (w.insert + c)
  | substitute (a b : α) (h : Alignment w x y c) :
      Alignment w (a :: x) (b :: y) (w.substitute + c)

/-- Restricted alignment. A transposition consumes two source and target symbols,
so its output cannot participate in a subsequent edit. -/
inductive Restricted {α : Type*} (w : Costs) : List α → List α → ℝ → Prop
  | nil : Restricted w [] [] 0
  | keep (a : α) (h : Restricted w x y c) : Restricted w (a :: x) (a :: y) c
  | delete (a : α) (h : Restricted w x y c) : Restricted w (a :: x) y (w.delete + c)
  | insert (a : α) (h : Restricted w x y c) : Restricted w x (a :: y) (w.insert + c)
  | substitute (a b : α) (h : Restricted w x y c) :
      Restricted w (a :: x) (b :: y) (w.substitute + c)
  | transpose (a b : α) (h : Restricted w x y c) :
      Restricted w (a :: b :: x) (b :: a :: y) (w.transpose + c)

/-- An unrestricted script edits any position in the current string. -/
inductive Script {α : Type*} (w : Costs) : List α → List α → ℝ → Prop
  | refl (x : List α) : Script w x x 0
  | delete (p : List α) (a : α) (h : Script w (p ++ x) y c) :
      Script w (p ++ a :: x) y (w.delete + c)
  | insert (p : List α) (a : α) (h : Script w (p ++ a :: x) y c) :
      Script w (p ++ x) y (w.insert + c)
  | substitute (p : List α) (a b : α) (h : Script w (p ++ b :: x) y c) :
      Script w (p ++ a :: x) y (w.substitute + c)
  | transpose (p : List α) (a b : α) (h : Script w (p ++ b :: a :: x) y c) :
      Script w (p ++ a :: b :: x) y (w.transpose + c)

def Normalizable (α : Type*) (w : Costs) : Prop :=
  ∀ (x y : List α) (c : ℝ), Script w x y c →
    ∃ d, Restricted w x y d ∧ d ≤ c

noncomputable def restrictedDistance (w : Costs) (x y : List α) : ℝ :=
  sInf {c | Restricted w x y c}

noncomputable def unrestrictedDistance (w : Costs) (x y : List α) : ℝ :=
  sInf {c | Script w x y c}

end UniformEdit
-- END COPIED DEFINITIONS

namespace UniformEditChallenge

open UniformEdit

theorem uniform_cost_characterization {α : Type*} {w : Costs}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ (x y : List α), restrictedDistance w x y = unrestrictedDistance w x y) ↔
      min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose := by sorry

theorem script_normalization {α : Type*} {w : Costs}
    (hw : w.Nonnegative)
    (hT : min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose)
    {x y : List α} {c : ℝ} (h : Script w x y c) :
    ∃ d, Alignment w x y d ∧ d ≤ c := by sorry

theorem quantitative_gap {α : Type*} {w : Costs}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (2 * w.substitute) (w.insert + w.delete) - w.transpose ≤
      restrictedDistance w [a, b] [b, c, a] -
        unrestrictedDistance w [a, b] [b, c, a] := by sorry

theorem witness_triangle_failure {α : Type*} {w : Costs}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : w.transpose < min (2 * w.substitute) (w.insert + w.delete)) :
    restrictedDistance w [a, b] [b, a] + restrictedDistance w [b, a] [b, c, a] <
      restrictedDistance w [a, b] [b, c, a] := by sorry

end UniformEditChallenge
