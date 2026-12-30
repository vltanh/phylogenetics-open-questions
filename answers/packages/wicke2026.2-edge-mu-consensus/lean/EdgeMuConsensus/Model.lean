module

public import Mathlib

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace EdgeMuConsensusDraft

noncomputable def suffixVector {P X : Type*} (leafCounts : P → X → ℕ)
    (hybrid : X → ℕ) (suffix : Finset P) : X → ℕ :=
  fun x => hybrid x + ∑ p ∈ suffix, leafCounts p x

noncomputable def profileLoss {K I : Type*} [Fintype K] [Fintype I]
    (weight : I → ℚ) (input : I → K → ℕ) (candidate : K → ℕ) : ℚ :=
  ∑ i, weight i * ∑ key, |(candidate key : ℚ) - input i key|

noncomputable def increase {K I : Type*} [Fintype I] (weight : I → ℚ)
    (input : I → K → ℕ) (background : K → ℕ) (key : K) : ℚ :=
  (∑ i, weight i) - 2 * ∑ i, if background key < input i key then weight i else 0

def bump {K : Type*} [DecidableEq K] (background : K → ℕ)
    (selected : Finset K) : K → ℕ :=
  fun key => background key + if key ∈ selected then 1 else 0

noncomputable def chainCost {P : Type*} [DecidableEq P]
    (suffixCost : Finset P → ℚ) : List P → ℚ
  | [] => 0
  | p :: ps => suffixCost ((p :: ps).toFinset) + chainCost suffixCost ps

def realizes {P : Type*} [DecidableEq P] (ports : Finset P) (order : List P) : Prop :=
  order.Nodup ∧ order.toFinset = ports

def optimalChain {P : Type*} [DecidableEq P] (cost : Finset P → ℚ)
    (ports : Finset P) (value : ℚ) : Prop :=
  (∃ order, realizes ports order ∧ chainCost cost order = value) ∧
  ∀ order, realizes ports order → value ≤ chainCost cost order

def nestedLoss (outer inner : Fin 2) : ℚ :=
  if inner = 1 then 14 else if outer = 1 then 2 else 0

end EdgeMuConsensusDraft
