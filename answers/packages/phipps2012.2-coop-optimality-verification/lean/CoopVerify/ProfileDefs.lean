module

public import CoopVerify.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

/-- Each bit describes one side of an aligned sequence of split endpoints. -/
abbrev Bits := Bool × Bool

def idle : Bits := (false,false)

def allowed (mask event : Bits) : Prop :=
  (event.1 = true → mask.1 = true) ∧ (event.2 = true → mask.2 = true)

def advance (s e : Bits) : Bits := (xor s.1 e.1, xor s.2 e.2)

def effort (w : List Bits) : ℕ := (w.map (fun s => s.1.toNat + s.2.toNat)).sum

def active (w : List Bits) := w.filter (· ≠ idle)

def finish : Bits → List Bits → Bits
  | s, [] => s
  | s, e :: es => finish (advance s e) es

def visits : Bits → List Bits → Finset Bits
  | s, [] => {s}
  | s, e :: es => insert s (visits (advance s e) es)

def profile (masks : List Bits) : Set (List Bits) :=
  {es | ∃ y, List.Forall₂ allowed masks y ∧ effort y ≤ 2 ∧ active y = es}

structure Reading where
  start : Bits
  stop : Bits
  states : Finset Bits
  changes : ℕ

def readBits (s : Bits) (y : List Bits) : Reading := ⟨s,finish s y,visits s y,effort y⟩

variable {M : Type}

/-- The joining predicate tests the seams between cells and the total number of flips. -/
def Panel (w : M → List Bits) (join : (M → Reading) → Prop)
    (extend : (M → Reading) → Prop) : Prop :=
  ∀ (start : M → Bits) (ys : M → List Bits),
   (∀ j, List.Forall₂ allowed (w j) (ys j)) → (∀ j, effort (ys j) ≤ 2) →
   let summary := fun j => readBits (start j) (ys j)
   join summary → extend summary

end
end CoopVerify
