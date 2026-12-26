module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace FSAAnnealing

def Acyclic {V : Type*} (arc : V → V → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen arc x x

def quotientRel {V W : Type*} (arc : V → V → Prop) (q : V → W) : W → W → Prop :=
  fun a b => ∃ x y, q x = a ∧ q y = b ∧ arc x y

def interactionRel {V W : Type*} (arc : V → V → Prop)
    (q : V → W) (contracted : Set W) : W → W → Prop :=
  fun a b => a ∈ contracted ∧ b ∈ contracted ∧
    ∃ x y, q x = a ∧ q y = b ∧ Relation.TransGen arc x y

abbrev Value := WithBot (WithTop ℝ)

noncomputable def quotientPriority (n d : ℝ) : Value :=
  if 0 < d then (((n / d : ℝ) : WithTop ℝ) : Value)
  else if 0 < n then ((⊤ : WithTop ℝ) : Value)
  else ⊥

variable {R : Type*} [DecidableEq R]

abbrev Column (R : Type*) := Finset R
abbrev Partition (R : Type*) := Finset (Column R)

structure Move (R : Type*) where
  left : Column R
  right : Column R
  deriving DecidableEq

structure Instance (R : Type*) where
  rowArc : R → R → Prop
  numerator : R → R → ℝ
  denominator : R → R → ℝ
  cutoff : ℝ
  columnKey : Column R → ℕ
  tieKey : Move R → ℕ

variable [Fintype R]

def partitioned (p : Partition R) : Prop :=
  (∀ b ∈ p, b.Nonempty) ∧
  ∀ r : R, ∃! b, b ∈ p ∧ r ∈ b

def columnArc (inst : Instance R) (p : Partition R) (a b : Column R) : Prop :=
  a ∈ p ∧ b ∈ p ∧ ∃ x ∈ a, ∃ y ∈ b, inst.rowArc x y

def Good (inst : Instance R) (p : Partition R) : Prop :=
  partitioned p ∧ Acyclic (columnArc inst p)

def endpoints (e : Move R) : Finset (Column R) := {e.left, e.right}

def contract (p : Partition R) (batch : List (Move R)) : Partition R :=
  let used := batch.foldl (fun seen e => seen ∪ endpoints e) ∅
  (p \ used) ∪ (batch.map (fun e => e.left ∪ e.right)).toFinset

noncomputable def priority (inst : Instance R) (e : Move R) : Value :=
  quotientPriority (∑ x ∈ e.left, ∑ y ∈ e.right, inst.numerator x y)
    (∑ x ∈ e.left, ∑ y ∈ e.right, inst.denominator x y)

def accepted (inst : Instance R) (p : Partition R) (e : Move R) : Prop :=
  e.left ∈ p ∧ e.right ∈ p ∧ inst.columnKey e.left < inst.columnKey e.right ∧
  ((inst.cutoff : WithTop ℝ) : Value) ≤ priority inst e ∧
  Good inst (contract p [e])

def higher (inst : Instance R) (e f : Move R) : Prop :=
  priority inst f < priority inst e ∨
    (priority inst e = priority inst f ∧ inst.tieKey e < inst.tieKey f)

def trace (inst : Instance R) (p : Partition R) : List (Move R) → Prop
  | [] => True
  | e :: es => accepted inst p e ∧
    (∀ f, accepted inst p f → f = e ∨ higher inst e f) ∧
    trace inst (contract p [e]) es

def WellWeighted (inst : Instance R) : Prop :=
  0 < inst.cutoff ∧ Function.Injective inst.columnKey ∧ Function.Injective inst.tieKey ∧
  (∀ x y, inst.numerator x y = inst.numerator y x) ∧
  (∀ x y, inst.denominator x y = inst.denominator y x) ∧
  (∀ x y, 0 ≤ inst.denominator x y) ∧
  ∀ x y, inst.denominator x y = 0 → 0 ≤ inst.numerator x y

def Certified (inst : Instance R) (p : Partition R) (batch : List (Move R)) : Prop :=
  batch ≠ [] ∧
  (∀ e ∈ batch, accepted inst p e) ∧
  batch.Pairwise (fun e f => Disjoint (endpoints e) (endpoints f)) ∧
  batch.Pairwise (higher inst) ∧
  Good inst (contract p batch) ∧
  ∀ e ∈ batch, ∀ f, accepted inst p f → f ∉ batch → priority inst f < priority inst e

end FSAAnnealing
