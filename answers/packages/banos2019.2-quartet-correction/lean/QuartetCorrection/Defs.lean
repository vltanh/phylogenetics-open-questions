module

public import Mathlib

@[expose] public section

open scoped BigOperators
namespace QuartetCorrection

structure Call (A : Type*) where
  cyclic : Bool
  pairs : Finset (Finset A)
  deriving DecidableEq

inductive ReducedFive where
  -- Leaves 0,1 and 3,4 are consecutive cherry pairs of the tree.
  | tree (order : Fin 5 ≃ Fin 5)
  -- Leaves 0,1 are the cherry. Its port precedes leaves 2,3,4.
  | square (order : Fin 5 ≃ Fin 5)
  -- Leaves are listed around the cycle, starting with the hybrid.
  | pentagon (order : Fin 5 ≃ Fin 5)

def quartet (omitted : Fin 5) : Finset (Fin 5) :=
  Finset.univ.erase omitted

def splitCall {A : Type*} [DecidableEq A] (support pair : Finset A) : Call A :=
  ⟨false, {pair, support \ pair}⟩

def cyclicCall (cycle : List (Fin 5)) : Call (Fin 5) :=
  let entry := fun i => cycle.getD i 0
  ⟨true, {{entry 0, entry 2}, {entry 1, entry 3}}⟩

def fiveCall (network : ReducedFive) (omitted : Fin 5) : Call (Fin 5) :=
  match network with
  | .tree order =>
      let first : Finset (Fin 5) := {order 0, order 1}
      let last : Finset (Fin 5) := {order 3, order 4}
      splitCall (quartet omitted) (if omitted ∈ first then last else first)
  | .square order =>
      let cherry : Finset (Fin 5) := {order 0, order 1}
      if omitted ∈ cherry then
        let representative := if omitted = order 0 then order 1 else order 0
        cyclicCall [representative, order 2, order 3, order 4]
      else splitCall (quartet omitted) cherry
  | .pentagon order =>
      if omitted = order 0 then
        splitCall (quartet omitted) {order 1, order 2}
      else cyclicCall ((List.ofFn order).filter (fun i => i != omitted))

variable {Q V L : Type*} [DecidableEq Q] [Fintype V] [DecidableEq L]

def votesFor (vote : V → Option L) (label : L) : Finset V :=
  Finset.univ.filter (fun v => vote v = some label)

noncomputable def wrongFor (vote : V → Option L) (truth : L) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ l, vote v = some l ∧ l ≠ truth)

def hamming [Fintype Q] (x y : Q → L) : ℕ :=
  (Finset.univ.filter (fun q => x q ≠ y q)).card

def wrongCount [Fintype Q] (truth : Q → L) (observed : Q → Option L) : ℕ :=
  (Finset.univ.filter (fun q => observed q ≠ none ∧ observed q ≠ some (truth q))).card

def eraseCount [Fintype Q] (observed : Q → Option L) : ℕ :=
  (Finset.univ.filter (fun q => observed q = none)).card

def matchesBudget [Fintype Q] (truth : Q → L) (observed : Q → Option L)
    (t e : ℕ) : Prop :=
  wrongCount truth observed ≤ t ∧ eraseCount observed ≤ e

end QuartetCorrection
