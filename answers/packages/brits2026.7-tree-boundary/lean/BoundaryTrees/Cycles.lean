module

public import BoundaryTrees.Tests

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def balance (o : X) (g : X → Character) :=
  Function.update g o (∑ x ∈ univ.erase o, g x)

def canonical (o : X) (s : Finset X) := if o ∈ s then sᶜ else s

structure Cycle (X : Type) [Fintype X] [DecidableEq X] where
  n : ℕ
  edge : Fin n
  hub : Finset X
  left : Fin n → Finset X
  disjoint : ∀ i, Disjoint hub (left i)
  exposed : ∀ i j, i < j → ∃ w, w ∉ left i ∧ w ∈ left j
  parents : ∃ x y z : X, z ∈ hub ∧ y ∉ hub ∧ (∀ i, x ∈ left i) ∧ ∀ i, y ∉ left i

variable {C : Cycle X}

def Cycle.right (C : Cycle X) (i : Fin C.n) := (C.left i ∪ C.hub)ᶜ

def Cycle.samePort (C : Cycle X) (x y : X) := (x ∈ C.hub ↔ y ∈ C.hub) ∧
  ∀ i, x ∈ C.left i ↔ y ∈ C.left i

def Cycle.confined (C : Cycle X) (s : Finset X) :=
  ∀ x ∈ s, ∀ y ∈ s, C.samePort x y

def Cycle.far (C : Cycle X) (u : X) : Finset X := by
  classical
  exact univ.filter (fun x => ¬ C.samePort u x)

def Cycle.sparse (C : Cycle X) (g : X → Character) : Prop :=
  ∀ x y, g x ≠ 0 → g y ≠ 0 → C.samePort x y → x = y

structure CycleData (C : Cycle X) where
  prob : ℝ
  d : Spectrum
  e : Spectrum
  back : Fin C.n → Spectrum

def CycleData.active (b : CycleData C) (D : Law) :=
  0 < b.prob ∧ b.prob < 1 ∧ D.accepts b.d ∧ D.accepts b.e ∧ ∀ i, D.accepts (b.back i)

def CycleData.A (b : CycleData C) : Spectrum := fun h => b.prob * b.d h
def CycleData.B (b : CycleData C) : Spectrum := fun h => (1-b.prob) * b.e h
def CycleData.seg (b : CycleData C) (I : Finset (Fin C.n)) : Spectrum :=
  fun h => ∏ i ∈ I, b.back i h
def CycleData.f (b : CycleData C) := b.seg univ
def CycleData.core (b : CycleData C) : Signal X := fun g =>
  b.A (∑ x ∈ C.hub, g x) * (∏ i, factor (C.right i) (b.back i) g) +
  b.B (∑ x ∈ C.hub, g x) * (∏ i, factor (C.left i) (b.back i) g)

def CycleData.reduced (b : CycleData C) (i : Fin C.n) :=
  localCriterion b.f b.A b.B ∧ ∀ j, j ≠ i → b.back j = identity

def CycleData.L (b : CycleData C) := leftConnector b.f b.A b.B
def CycleData.R (b : CycleData C) := rightConnector b.f b.A b.B
def CycleData.Z (b : CycleData C) := hybridConnector b.f b.A b.B

def atCut (o : X) (s : Finset X) (a : Spectrum) (t : Finset X) :=
  if canonical o s = t then a else identity

def CycleData.insert (b : CycleData C) (o : X) (i : Fin C.n) (t : Finset X) : Spectrum := fun h =>
  atCut o (C.left i) b.L t h * atCut o (C.right i) b.R t h * atCut o C.hub b.Z t h

structure Layout (X : Type) [Fintype X] [DecidableEq X] (o : X) where
  base : TreeSplits X o
  count : ℕ
  cycle : Fin count → Cycle X
  hubs : ∀ i, canonical o (cycle i).hub ∈ base.sides
  localCuts : ∀ i s, s ∈ base.sides → ∃ u, (cycle i).confined (canonical u s)
  localCycles : ∀ i j, i ≠ j → ∃ u, (cycle i).confined ((cycle j).far u)
  refine : ∀ k : (i : Fin count) → Fin (cycle i).n, ∃ T : TreeSplits X o, base.sides ⊆ T.sides ∧
    ∀ i, canonical o ((cycle i).left (k i)) ∈ T.sides ∧ canonical o ((cycle i).right (k i)) ∈ T.sides

variable {o : X}

abbrev Layout.Data (H : Layout X o) := (i : Fin H.count) → CycleData (H.cycle i)
abbrev Layout.Choice (H : Layout X o) := (i : Fin H.count) → Fin (H.cycle i).n

def Layout.legal (H : Layout X o) (D : Law) (b : H.Data) (a : Finset X → Spectrum) :=
  D.channels H.base.sides a ∧ ∀ i, (b i).active D

def Layout.signal (H : Layout X o) (b : H.Data) (a : Finset X → Spectrum) : Signal X := fun g =>
  extend one H.base.sides a g * ∏ i, (b i).core (balance o g)

def Layout.joined (H : Layout X o) (b : H.Data) (a : Finset X → Spectrum) (k : H.Choice)
    (s : Finset X) : Spectrum := fun h => a s h * ∏ i, (b i).insert o (k i) s h

def Layout.image (H : Layout X o) (D : Law) : Set (Signal X) :=
  {Q | ∃ b a, H.legal D b a ∧ Q = H.signal b a}

end
end BoundaryTrees
