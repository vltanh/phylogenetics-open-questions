module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace SubnetworkRepairDraft

def differing {I A : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (left right : I → A) : Finset I :=
  active.filter (fun i => left i ≠ right i)

noncomputable def weightOn {I : Type*} (w : I → ℝ) (positions : Finset I) : ℝ :=
  ∑ i ∈ positions, w i

noncomputable def errorCost {I A : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (w : I → ℝ) (truth received : I → A) : ℝ :=
  weightOn w (differing active truth received)

def votePositions {I T B : Type*} [DecidableEq I] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I) (votes : I → T → B)
    (triple : T) (x : B) : Finset I :=
  (coverage triple ∩ active).filter (fun i => votes i triple = x)

noncomputable def voteMass {I T B : Type*} [DecidableEq I] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I) (votes : I → T → B) (w : I → ℝ)
    (triple : T) (x : B) : ℝ :=
  weightOn w (votePositions active coverage votes triple x)

end SubnetworkRepairDraft
