module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace DirectRF
open Finset

def Flat {V : Type} (e : V → V → Prop) (s : Finset V) (c : V → Bool) : Prop :=
  ∀ a b, e a b → a ∉ s → b ∉ s → c a = c b

def Link {V : Type} (e : V → V → Prop) (a b : V) := e a b ∨ e b a

def Scan {V : Type} (tree rest : V → V → Prop) (root : V → V) (time : V → ℕ) : Prop :=
  (∀ a b, tree a b → root a = root b ∧ time a < time b) ∧
  (∀ a, a ≠ root a → ∃ b, tree b a) ∧
  (∀ a b, Link rest a b → root a = root b ∧ ∃ p, tree p b ∧ time p < time a)

inductive Passes {V : Type} : ℕ → (V → V → Prop) → (V → V → Prop) → Prop where
  | base {e f} (spans : ∀ c, Flat f ∅ c → Flat e ∅ c) : Passes 0 e f
  | step {k e f t r u root time}
      (scan : Scan t r root time)
      (cover : ∀ a b, e a b → Link t a b ∨ r a b)
      (incl : ∀ a b, t a b → f a b) (keep : ∀ a b, u a b → f a b)
      (sub : ∀ a b, u a b → r a b)
      (tail : Passes k r u) : Passes (k+1) e f

def Diff {L : Type} (g : L → ℕ) (r : ℕ → L) (f : L → Bool) (i : ℕ) : Prop :=
  ∃ z, g z = i ∧ f z ≠ f (r i)

def Split {L : Type} (g : L → ℕ) (r : ℕ → L) (f : L → Bool) (i : ℕ) : Prop :=
  ∀ j, Diff g r f j ↔ j = i ∧ i ≠ 0

def Moment {L : Type} (a : L → ℤ) (s : Finset L) :=
  (s.card, ∑ z ∈ s, a z, ∑ z ∈ s, a z ^ 2)

def sep (l u x : ℤ) := (2*x+1-2*l)*(2*x+1-2*u)

def Cell {L : Type} (s : Finset L) (x y : L → ℕ) (i j : ℕ) (f : L → Bool) :=
  s.filter fun z => x z = i ∧ y z = j ∧ f z = true

def Key {L : Type} (s : Finset L) (x y : L → ℕ) (r t : ℕ → L)
    (a : L → ℤ) (i j : ℕ) (f : L → Bool) :=
  (i, j, f ∘ r, f ∘ t, Moment a (Cell s x y i j f))

end DirectRF
