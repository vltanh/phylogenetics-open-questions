module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace StarGuard

structure Score (A : Type*) where
  cost : Option A → Option A → ℝ
  nonneg : ∀ x y, 0 ≤ cost x y
  symm : ∀ x y, cost x y = cost y x
  triangle : ∀ x y z, cost x z ≤ cost x y + cost y z
  blank : cost none none = 0

/-- A pair alignment with the stated column sum. -/
inductive Align {A} (s : Score A) : List A → List A → ℝ → Prop where
  | nil : Align s [] [] 0
  | del {x y c} (a : A) : Align s x y c → Align s (a::x) y (s.cost (some a) none + c)
  | ins {x y c} (b : A) : Align s x y c → Align s x (b::y) (s.cost none (some b) + c)
  | both {x y c} (a b : A) : Align s x y c → Align s (a::x) (b::y) (s.cost (some a) (some b) + c)

/-- Bellman's optimal pair-alignment score. -/
noncomputable def dist {A} (s : Score A) : List A → List A → ℝ
  | [], [] => 0
  | a::xs, [] => s.cost (some a) none + dist s xs []
  | [], b::ys => s.cost none (some b) + dist s [] ys
  | a::xs, b::ys => min (s.cost (some a) (some b) + dist s xs ys)
      (min (s.cost (some a) none + dist s xs (b::ys))
           (s.cost none (some b) + dist s (a::xs) ys))
termination_by xs ys => xs.length + ys.length

def guard {A} (a : A) (tail : List A) (i : Nat) := List.replicate i a ++ tail
noncomputable def mass {A} (s : Score A) (xs : List A) := (xs.map (fun a => s.cost (some a) none)).sum
noncomputable def intrinsic {A} (s : Score A) (xs : List A) := (xs.map (fun a => s.cost (some a) (some a))).sum
noncomputable def star {A} (s : Score A) (xs : List (List A)) (c : List A) :=
  (xs.map fun x => dist s c x).sum
def guards {A} (a : A) (tail : List A) (m : Nat) := (List.range (m+1)).map (guard a tail)
def template {A} (marker wild : A) (k n : Nat) :=
  (List.replicate n ([marker] ++ List.replicate (k+1) wild ++ [marker])).flatten

def longest {A} (leaves : List (List A)) : Nat := (leaves.map List.length).foldr max 0
def fresh {A} (a : A) (tail : List A) (leaves : List (List A)) := guard a tail (longest leaves+1)

def matchingCut (t : Nat) (color : Fin t × Bool → Bool) : Nat :=
  ∑ i : Fin t, if color (i,false) = color (i,true) then 0 else 1

def wangLeaves {A} (a marker wild : A) (k n : Nat) (others : List (List A)) :=
  guards a (template marker wild k n) (5*n*(k+1)) ++ others

end StarGuard
