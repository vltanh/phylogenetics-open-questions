import Mathlib

namespace IncrementGap

structure Geometry (A : Type*) where
  h : A → ℝ
  g : A → A → ℝ
  h_nonneg : ∀ x, 0 ≤ h x
  g_nonneg : ∀ x y, 0 ≤ g x y
  g_symm : ∀ x y, g x y = g y x
  g_le : ∀ x y, g x y ≤ h x
  g_diag : ∀ x, g x x = h x
  g_trans : ∀ x y z, min (g x y) (g y z) ≤ g x z

def Geometry.d {A : Type*} (G : Geometry A) (x y : A) : ℝ :=
  G.h x + G.h y - 2 * G.g x y

def Satisfies {V C : Type*} (cl : C → Fin 3 → V × Bool) (f : V → Bool) : Prop :=
  ∀ c, ∃ k, (cl c k).2 ≠ f (cl c k).1

structure Constraints {A V C : Type*} (G : Geometry A)
    (lit : V → Bool → A) (hub : V → A)
    (cl : C → Fin 3 → V × Bool) (aux : C → Fin 3 → A)
    (r δ : ℝ) : Prop where
  opposite : ∀ i, 2*r ≤ G.d (lit i false) (lit i true)
  hub_upper : ∀ i b, G.d (lit i b) (hub i) ≤ r+δ
  tip_upper : ∀ i b, G.h (lit i b) ≤ r+1+δ
  hub_sep : ∀ i j, i ≠ j → 2 ≤ G.d (hub i) (hub j)
  clause_upper : ∀ c k l, k ≠ l →
    G.d (aux c k) (lit (cl c l).1 (cl c l).2) ≤ r+1+δ
  clause_sep : ∀ c k l, k ≠ l → 2 ≤ G.d (aux c k) (aux c l)

inductive Label (V C : Type*) where
  | root
  | hub (i : V)
  | lit (i : V) (b : Bool)
  | aux (c : C) (k : Fin 3)
  deriving DecidableEq

def covered {V C : Type*} (cl : C → Fin 3 → V × Bool)
    (c : C) (k : Fin 3) (i : V) (b : Bool) : Prop :=
  ∃ l : Fin 3, l ≠ k ∧ cl c l = (i,b)

noncomputable def lower {V C : Type*} [DecidableEq V] [DecidableEq C]
    (cl : C → Fin 3 → V × Bool) (x y : Label V C) : ℝ := by
  classical
  exact match x, y with
  | .root, .lit _ _ | .lit _ _, .root => 7
  | .hub i, .hub j => if i = j then 0 else 2
  | .hub i, .lit j _ | .lit j _, .hub i => if i = j then 6 else 10
  | .lit i b, .lit j b' => if i = j then (if b = b' then 0 else 20) else 18
  | .aux c k, .lit i b | .lit i b, .aux c k =>
      if covered cl c k i b then 7 else 9
  | .aux c k, .aux c' k' => if c = c' ∧ k ≠ k' then 2 else 0
  | _, _ => 0

def Fits {A : Type*} (D : A → A → ℝ) (G : Geometry A) (t : ℝ) : Prop :=
  ∀ x y, D x y ≤ G.d x y ∧ G.d x y ≤ D x y + t

def third (k p : Fin 3) : Fin 3 :=
  if k ≠ 0 ∧ p ≠ 0 then 0 else if k ≠ 1 ∧ p ≠ 1 then 1 else 2

noncomputable def depth {V C : Type*} (f : V → Bool) (p : C → Fin 3) :
    Label V C → ℝ
  | .root => 0
  | .hub _ => 1
  | .lit i b => if b = f i then 11 else 9
  | .aux c k => if k = p c then 0 else 2

def branch {V C : Type*} (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) : Label V C → Option (V × Bool)
  | .root => none
  | .hub i => some (i,f i)
  | .lit i b => some (i,b)
  | .aux c k => if k = p c then none else some (cl c (third k (p c)))

end IncrementGap
