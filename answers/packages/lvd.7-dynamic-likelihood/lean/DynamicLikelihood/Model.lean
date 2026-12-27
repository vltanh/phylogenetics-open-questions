module

public import Mathlib

public noncomputable section

namespace DynamicLikelihood

open Finset
open scoped BigOperators

def conditionalLeft {State Internal : Type*} [Fintype Internal]
    (factor : State → Internal → ℝ) (x : State) : ℝ :=
  ∑ z, factor x z

def unaryEdge {State : Type*} [DecidableEq State]
    (p : State → ℝ) (pinned x y : State) : ℝ :=
  if y = pinned then p x else 0

def decorate {State : Type*}
    (matrix : Matrix State State ℝ) (weights : State → ℝ) : Matrix State State ℝ :=
  fun x y => matrix x y * weights y

def sideProduct {State : Type*}
    (unary : State → ℝ) (virtualChildren : List (State → ℝ)) (x : State) : ℝ :=
  unary x * (virtualChildren.map (fun m => m x)).prod

def pathValue {State : Type*} [Fintype State] [DecidableEq State]
    (factors : List (Matrix State State ℝ)) : Matrix State State ℝ :=
  factors.foldr (fun a b => a * b) 1

def pathMessage {State : Type*} [Fintype State] [DecidableEq State]
    (factors : List (Matrix State State ℝ)) : State → ℝ :=
  (pathValue factors).mulVec (fun _ => 1)

end DynamicLikelihood
