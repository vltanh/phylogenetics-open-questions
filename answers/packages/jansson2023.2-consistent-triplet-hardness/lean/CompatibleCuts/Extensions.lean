module

public import CompatibleCuts.Defs

@[expose] public section
namespace CompatibleCuts

open Finset

variable {V : Type*} [DecidableEq V]

def Tagged (T : Finset (V × V)) (H : Hierarchy V) (u v : V) : Prop :=
  Displays H (u, false) (u, true) (v, decide ((u, v) ∈ T))

noncomputable def taggedScore (T : Finset (V × V)) (H : Hierarchy V) (E : Finset (V × V)) : ℕ :=
  ∑ e ∈ E, (indicator (Tagged T H e.1 e.2) + indicator (Tagged T H e.2 e.1))

noncomputable def taggedLoad (T E : Finset (V × V)) (v : V) (b : Bool) : ℕ :=
  ∑ e ∈ inputTriplets E, indicator (v = e.1 ∨ (v = e.2 ∧ b = decide (e ∈ T)))

def destinations (E : Finset (V × V)) (v : V) : Finset (V × V) :=
  (inputTriplets E).filter (fun e => v = e.2)

variable [Fintype V]

def OptimumAt (T E : Finset (V × V)) (q b : ℕ) : Prop :=
  (∀ H : Hierarchy V, IsTree H → H.card = q → taggedScore T H E ≤ b) ∧
    ∃ H : Hierarchy V, IsTree H ∧ H.card = q ∧ taggedScore T H E = b

section

variable {C : Type*} [Fintype C] [LinearOrder C]

/-- The palette positions other than the two available to endpoints. -/
def Reserved (a b i : C) : Prop := i ≠ a ∧ i ≠ b

/-- A clique edge, or an edge from the left or right endpoint to the clique. -/
noncomputable def guardSet (a b : C) : Finset (Option Bool × C × C) := by
  classical
  exact univ.filter fun
    | (none,i,j) => i < j
    | (some _,i,j) => (i = a ∧ Reserved a b j) ∨ (Reserved a b i ∧ i ≠ j)

def guardCross (x y p : C → C) : Option Bool × C × C → Prop
  | (none,i,j) => p i ≠ p j
  | (some false,i,j) => x i ≠ p j
  | (some true,i,j) => y i ≠ p j

noncomputable def edgeReward (a b : C) (x y p : C → C) : ℕ := by
  classical
  exact ((guardSet a b).filter (guardCross x y p)).card + indicator (x a ≠ y a)

noncomputable def decode (a b : C) (x : C → C) : Fin 2 := by
  classical
  exact if ∃ t, t < x a ∧ ∀ i, Reserved a b i → x i ≠ t then 1 else 0

def paint (a b : C) (d : Fin 2) (i : C) : C :=
  if i = a then (if d = 0 then a else b) else i

noncomputable def graphReward {W : Type*} (a b : C) (E : Finset (W × W))
    (x : W → C → C) (p : W × W → C → C) : ℕ :=
  ∑ e ∈ E, edgeReward a b (x e.1) (x e.2) (p e)

end

end CompatibleCuts
