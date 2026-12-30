module
public import QuartetBootstrap.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

variable {X : Type}

def iterateFit (step : X → Option X) (stop : X → X → Bool) : ℕ → X → Option X
  | 0, _ => none
  | n+1, x =>
    match step x with
    | none => none
    | some y => if stop x y then some x else iterateFit step stop n y

inductive Accepted (step : X → Option X) (stop : X → X → Bool) : ℕ → X → X → Prop
  | last {x y n} (valid : step x = some y) (small : stop x y) : Accepted step stop (n+1) x x
  | next {x y z n} (valid : step x = some y) (large : stop x y = false)
      (tail : Accepted step stop n y z) : Accepted step stop (n+1) x z

def chooseFit (score : X → ℝ) : List X → Option X
  | [] => none
  | x :: xs =>
    match chooseFit score xs with
    | none => some x
    | some y => if score y ≤ score x then some x else some y

end QuartetBootstrap
