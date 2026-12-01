import Mathlib

namespace OneSided

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clauses (n m : ℕ) := Fin m → Fin 3 → Lit n

inductive Vertex (n m : ℕ) where
  | center
  | hub (i : Fin n)
  | lit (l : Lit n)
  | clause (j : Fin m) (k : Fin 3)
  deriving DecidableEq

open Vertex

def Separated {n m : ℕ} (C : Clauses n m) : Prop :=
  ∀ j, Function.Injective (fun k => (C j k).1)

def Satisfiable {n m : ℕ} (C : Clauses n m) : Prop :=
  ∃ a : Fin n → Bool, ∀ j, ∃ k, (C j k).2 = a (C j k).1

structure TreeLike {X : Type*} (d : X → X → ℝ) : Prop where
  zero : ∀ x, d x x = 0
  nonneg : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  four : ∀ w x y z,
    d w x + d y z ≤ d w y + d x z ∨
    d w x + d y z ≤ d w z + d x y

def Involved {n m : ℕ} (C : Clauses n m) (j : Fin m)
    (k : Fin 3) (l : Lit n) : Prop :=
  ∃ t : Fin 3, t ≠ k ∧ C j t = l

noncomputable def base {n m : ℕ} (C : Clauses n m) :
    Vertex n m → Vertex n m → ℝ := by
  classical
  exact fun x y => match x, y with
    | .center, .lit _ => 700
    | .lit _, .center => 700
    | .center, _ => 0
    | _, .center => 0
    | .hub i, .hub j => if i = j then 0 else 200
    | .hub i, .lit l => if i = l.1 then 600 else 1000
    | .lit l, .hub i => if i = l.1 then 600 else 1000
    | .lit l, .lit l' => if l.1 = l'.1 then 2000 else 1800
    | .hub _, .clause _ _ => 0
    | .clause _ _, .hub _ => 0
    | .lit l, .clause j k => if Involved C j k l then 700 else 900
    | .clause j k, .lit l => if Involved C j k l then 700 else 900
    | .clause j _, .clause j' _ => if j = j' then 200 else 0

noncomputable def data {n m : ℕ} (C : Clauses n m)
    (x y : Vertex n m) : ℝ :=
  if x = y then 0 else base C x y + 1

def Fits {n m : ℕ} (C : Clauses n m) (budget : ℝ) : Prop :=
  ∃ d : Vertex n m → Vertex n m → ℝ, TreeLike d ∧
    ∀ x y, data C x y ≤ d x y ∧ d x y ≤ data C x y + budget

end OneSided

namespace OneSided

theorem gap {n m : ℕ} (hn : 2 ≤ n) (C : Clauses n m)
    (hc : Separated C) :
    (Satisfiable C ↔ Fits C 400) ∧ (Satisfiable C ↔ Fits C 402) := by
  sorry

end OneSided
