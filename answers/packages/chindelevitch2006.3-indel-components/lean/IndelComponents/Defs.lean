module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace IndelComponents

open scoped BigOperators

abbrev Column (V : Type*) := V → Bool
abbrev Block (V : Type*) := List (Column V)
abbrev Coord (V : Type*) := (V × V) × Bool

structure Weights (V : Type*) where
  opening : Coord V → ℝ
  slope : Coord V → ℝ
  opening_nonneg : ∀ j, 0 ≤ opening j
  slope_nonneg : ∀ j, 0 ≤ slope j

variable {V : Type*} [DecidableEq V]

def coordinates (E : Finset (V × V)) : Finset (Coord V) :=
  E.product Finset.univ

def adjacent (E : Finset (V × V)) (u v : V) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

def edgeWalk (E : Finset (V × V)) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => adjacent E u v ∧ edgeWalk E (v :: rest)

def pathBetween (E : Finset (V × V)) (u v : V) (p : List V) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧ edgeWalk E p

def rooted (E : Finset (V × V)) (r : V) : Prop :=
  (∀ u v, ∃! p, pathBetween E u v p) ∧
  ∀ e ∈ E, ∃ p, pathBetween E r e.1 p ∧ pathBetween E r e.2 (p ++ [e.2])

def leaf (E : Finset (V × V)) (u : V) : Prop :=
  ∀ v, (u, v) ∉ E

def presentLeaf (E : Finset (V × V)) (input : Column V) (u : V) : Prop :=
  leaf E u ∧ input u = true

def hull (E : Finset (V × V)) (input : Column V) (u : V) : Prop :=
  ∃ x y p, presentLeaf E input x ∧ presentLeaf E input y ∧
    pathBetween E x y p ∧ u ∈ p

def weakColumn (E : Finset (V × V)) (input c : Column V) : Prop :=
  (∀ u, leaf E u → c u = input u) ∧ (∀ u, hull E input u → c u = true)

def trimmedColumn (E : Finset (V × V)) (input c : Column V) : Prop :=
  weakColumn E input c ∧
    ∀ u, c u = true → ∃ x p, presentLeaf E input x ∧
      pathBetween E x u p ∧ ∀ v ∈ p, c v = true

def away (E : Finset (V × V)) (input : Column V) (u v : V) : Prop :=
  ¬ hull E input v ∧ ∃ h p, hull E input h ∧ pathBetween E h v (p ++ [u, v])

def monotoneEdge (E : Finset (V × V)) (input : Column V)
    (e : V × V) (s t : Bool) : Prop :=
  (away E input e.1 e.2 → t = true → s = true) ∧
  (away E input e.2 e.1 → s = true → t = true)

def fixedBit (E : Finset (V × V)) (input : Column V) (u : V) (s : Bool) : Prop :=
  (leaf E u → s = input u) ∧ (hull E input u → s = true) ∧
  ((¬ ∃ x, presentLeaf E input x) → s = false)

def allowedPair (E : Finset (V × V)) (input : Column V)
    (e : V × V) (s t : Bool) : Prop :=
  fixedBit E input e.1 s ∧ fixedBit E input e.2 t ∧ monotoneEdge E input e s t

def feasible (rule : Column V → Column V → Prop) (data block : Block V) : Prop :=
  List.Forall₂ rule data block

def flagsAnchor (e : V × V) (c : Column V) : Bool :=
  c e.1 && c e.2

def mismatch (j : Coord V) (c : Column V) : Bool :=
  (c j.1.1 == j.2) && (c j.1.2 == !j.2)

def update (j : Coord V) (flag : Bool) (c : Column V) : Bool :=
  if flagsAnchor j.1 c then false else flag || mismatch j c

def leftFlag (j : Coord V) (P : Block V) : Bool :=
  P.foldl (update j) false

def rightFlag (j : Coord V) (Q : Block V) : Bool :=
  leftFlag j Q.reverse

noncomputable def indicator (b : Bool) : ℝ :=
  if b then 1 else 0

noncomputable def stepCharge (W : Weights V) (j : Coord V) (flag : Bool) (c : Column V) : ℝ :=
  indicator (mismatch j c) * (W.slope j + indicator (!flag) * W.opening j)

noncomputable def directionalCost (W : Weights V) (j : Coord V) : Bool → Block V → ℝ
  | _, [] => 0
  | flag, c :: rest => stepCharge W j flag c + directionalCost W j (update j flag c) rest

noncomputable def cost (E : Finset (V × V)) (W : Weights V) (P : Block V) : ℝ :=
  ∑ j ∈ coordinates E, directionalCost W j false P

noncomputable def discount (E : Finset (V × V)) (W : Weights V) (P Q : Block V) : ℝ :=
  ∑ j ∈ coordinates E, W.opening j * indicator (leftFlag j P && rightFlag j Q)

def varies (family : Set (Block V)) (flag : Block V → Bool) : Prop :=
  ∃ P ∈ family, ∃ Q ∈ family, flag P ≠ flag Q

noncomputable def live (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) : Finset (Coord V) := by
  classical
  exact (coordinates E).filter fun j =>
    0 < W.opening j ∧ varies A (leftFlag j) ∧ varies B (rightFlag j)

noncomputable def budget (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) : ℝ := by
  classical
  exact ∑ j ∈ (coordinates E).filter (fun j =>
    (∃ P ∈ A, leftFlag j P = true) ∧ (∃ Q ∈ B, rightFlag j Q = true)), W.opening j

noncomputable def rightConstants (E : Finset (V × V))
    (B : Set (Block V)) : Finset (Coord V) := by
  classical
  exact (coordinates E).filter fun j => ∀ Q ∈ B, rightFlag j Q = true

noncomputable def corrected (E : Finset (V × V)) (W : Weights V)
    (B : Set (Block V)) (P : Block V) : ℝ :=
  cost E W P - ∑ j ∈ rightConstants E B, W.opening j * indicator (leftFlag j P)

noncomputable def transitionCharge (E : Finset (V × V)) (W : Weights V)
    (B : Set (Block V)) (P : Block V) (c : Column V) : ℝ :=
  ∑ j ∈ coordinates E, (stepCharge W j (leftFlag j P) c -
    if j ∈ rightConstants E B then
      W.opening j * indicator (update j (leftFlag j P) c) else 0)

def minimizes {α : Type*} (S : Set α) (f : α → ℝ) (x : α) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f x ≤ f y

def minimumIs {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) : Prop :=
  ∃ x, minimizes S f x ∧ f x = v

def twoSides (E : Finset (V × V)) (e : V × V) (x : V) : Prop :=
  ∃ p, pathBetween (E.erase e) e.1 x p

noncomputable def sideInput (E : Finset (V × V)) (e : V × V) (side : Bool) : Column V :=
  fun u => by
    classical
    exact decide (leaf E u ∧ (twoSides E e u ↔ side = true))

def fixtureEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)}

def fixtureLeft : Block (Fin 7) :=
  [![false, false, false, false, true, false, true]]

def fixtureRight : Block (Fin 7) :=
  [![false, false, false, false, false, false, true],
   ![false, false, false, true, false, true, false]]

noncomputable def unitWeights (V : Type*) : Weights V where
  opening := fun _ => 1
  slope := fun _ => 0
  opening_nonneg := by intro j; norm_num
  slope_nonneg := by intro j; exact le_rfl

noncomputable def fixtureWeights (B : ℕ) : Weights (Fin 7) where
  opening := fun j =>
    if j = ((1, 3), true) ∨ j = ((2, 6), false) then (B : ℝ)
    else if j = ((0, 2), false) ∨ j = ((0, 1), true) then (B : ℝ) + 2 else 1
  slope := fun _ => 0
  opening_nonneg := by intro j; split_ifs <;> positivity
  slope_nonneg := by intro j; exact le_rfl

end IndelComponents
-- END SHARED DEFINITIONS
