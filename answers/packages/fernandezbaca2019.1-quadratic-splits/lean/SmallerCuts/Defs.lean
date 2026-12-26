module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false

namespace SmallerCuts

/-- Sizes of the two forest trees immediately after deleting a tree edge. -/
structure Cut where
  left : ℕ
  right : ℕ

/-- The vertex count charged for one forest cut. -/
def Cut.smaller (cut : Cut) : ℕ := min cut.left cut.right

/-- Sum of the immediate smaller-side counts over a collection of cuts. -/
def totalSmaller (cuts : List Cut) : ℕ := (cuts.map Cut.smaller).sum

/-- The numerical record of a finite connected-component state. -/
structure GraphCounts where
  vertices : ℕ
  edges : ℕ
  components : ℕ

/-- The number of edges outside a spanning forest. -/
def GraphCounts.cycleRank (state : GraphCounts) : ℕ :=
  state.edges + state.components - state.vertices

/-- Each marked transition pays one unit. -/
def charge (flag : Bool) : ℕ := if flag then 1 else 0

/-- Number of marked transitions in a trace. -/
def charges (steps : List Bool) : ℕ := (steps.map charge).sum

/-- Component sizes along the trajectory of a surviving vertex. -/
inductive ShrinkTrace : ℕ → List Bool → ℕ → Prop where
  | nil (size : ℕ) : ShrinkTrace size [] size
  | cons {start next finish : ℕ} {marked : Bool} {steps : List Bool}
      (shrink : (if marked then 2 * next else next) ≤ start)
      (rest : ShrinkTrace next steps finish) : ShrinkTrace start (marked :: steps) finish

/-- Cycle-rank values along a deletion trajectory. -/
inductive RankTrace : ℕ → List Bool → ℕ → Prop where
  | nil (rank : ℕ) : RankTrace rank [] rank
  | cons {start next finish : ℕ} {replacement : Bool} {steps : List Bool}
      (drop : next + charge replacement ≤ start)
      (rest : RankTrace next steps finish) : RankTrace start (replacement :: steps) finish

end SmallerCuts
