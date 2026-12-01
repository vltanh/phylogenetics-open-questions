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

namespace StarGuardChallenge
open StarGuard

theorem attained {A} (s : Score A) (x y : List A) : Align s x y (dist s x y) := by
  sorry

theorem least {A} {s : Score A} {x y v} (h : Align s x y v) : dist s x y ≤ v := by
  sorry

theorem symmetric {A} (s : Score A) (x y : List A) : dist s x y = dist s y x := by
  sorry

theorem triangle {A} (s : Score A) (x y z : List A) :
    dist s x z ≤ dist s x y + dist s y z := by
  sorry

theorem nonnegative {A} (s : Score A) (x y : List A) : 0 ≤ dist s x y := by
  sorry

theorem padding_separation {A} (s : Score A) (a : A) (tail c : List A) (i h : Nat) :
    h * s.cost (some a) none ≤
      dist s c (guard a tail i) + dist s c (guard a tail (i+h)) := by
  sorry

theorem guard_distance {A} (s : Score A) (a : A) (tail : List A) (i h : Nat)
    (self : s.cost (some a) (some a) = 0) (diag : intrinsic s tail = 0) :
    dist s (guard a tail i) (guard a tail (i+h)) = h * s.cost (some a) none := by
  sorry

theorem guard_spread {A} (s : Score A) (a : A) (tail c : List A) (h : Nat)
    (others : List (List A)) :
    h * (h+1 : Nat) * s.cost (some a) none ≤ star s (guards a tail (2*h) ++ others) c := by
  sorry

theorem guard_diagonal {A} (s : Score A) (a : A) (tail c : List A) (m : Nat)
    (others : List (List A)) :
    (m+1 : Nat) * intrinsic s tail ≤ 2 * star s (guards a tail m ++ others) c := by
  sorry

theorem template_diagonal {A} (s : Score A) (marker wild : A) (k n : Nat) :
    intrinsic s (template marker wild k n) =
      n * (2*s.cost (some marker) (some marker) + (k+1 : Nat)*s.cost (some wild) (some wild)) := by
  sorry

theorem majority {A} (s : Score A) (g o : List (List A)) (t c : List A)
    (zero : ∀ x ∈ g, dist s t x = 0) :
    star s (g++o) t + ((g.length : ℝ) - o.length) * dist s c t ≤ star s (g++o) c := by
  sorry

theorem fresh_length {A} (a : A) (tail : List A) (leaves : List (List A)) (mem : tail ∈ leaves) :
    (fresh a tail leaves).length ≤ 2 * longest leaves + 1 := by
  sorry

theorem fresh_optimal {A} (s : Score A) (a : A) (tail : List A) (m : Nat) (o : List (List A))
    (free : s.cost (some a) none = 0) (diag : intrinsic s tail = 0) (count : o.length ≤ m+1) :
    let leaves := guards a tail m ++ o
    fresh a tail leaves ∉ leaves ∧ ∀ c, star s leaves (fresh a tail leaves) ≤ star s leaves c := by
  sorry

theorem matching_optimum (t : Nat) :
    (∀ color, matchingCut t color ≤ t) ∧ matchingCut t Prod.snd = t := by
  sorry

theorem guard_majority (k n : Nat) (hn : 0 < n) : n + 3*k + k*n < 5*n*(k+1)+1 := by
  sorry

theorem table_obstruction {A} (s : Score A) (a marker wild : A) (k : Nat) :
    (∀ α : ℝ, ∃ t : Nat, 0 < t ∧ ∀ (others : List (List A)) (c : List A),
      α*t < star s (wangLeaves a marker wild k (2*t) others) c) ∨
    (∀ n : Nat, 0 < n → ∀ others : List (List A), others.length ≤ n + 3*k + k*n →
      let T := template marker wild k n
      let X := wangLeaves a marker wild k n others
      fresh a T X ∉ X ∧ ∀ c, star s X (fresh a T X) ≤ star s X c) := by
  sorry

end StarGuardChallenge
