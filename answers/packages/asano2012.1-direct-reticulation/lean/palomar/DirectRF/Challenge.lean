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

namespace DirectRFChallenge
open DirectRF Finset Relation

theorem entry {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (v z : V) (p : ReflTransGen e v z) (other : g v ≠ g z) :
    ReflTransGen e v (root (g z)) := by
  sorry

theorem inside {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (anti : ∀ a b, ReflTransGen e a b → ReflTransGen e b a → a = b)
    (down : ∀ a, ReflTransGen e (root (g a)) a)
    (v z : V) (p : ReflTransGen e v z) (same : g v = g z) :
    ReflTransGen (fun a b => e a b ∧ g a = g b) v z := by
  sorry

theorem propagate {V : Type} (t r : V → V → Prop) (root : V → V) (time : V → ℕ)
    (scan : Scan t r root time) (s : Finset V) (c : V → Bool) (flat : Flat t s c)
    (v : V) (early : ∀ w ∈ s, time v ≤ time w) (b : V) (edge : Link r v b)
    (safe : b ∉ s) : c b = c (root v) := by
  sorry

theorem certificate {V : Type} {k : ℕ} {e f : V → V → Prop}
    (passes : Passes k e f) (s : Finset V) (c : V → Bool)
    (few : s.card ≤ k) (flat : Flat f s c) : Flat e s c := by
  sorry

theorem marks {L : Type} (x y : L → ℕ) (i j : ℕ) (f : L → Bool)
    (c : ℕ → Bool) (r : ℕ → L) (test : L → Prop)
    (e t : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop)
    (graph : ∀ z, e (.inl (x z)) (.inr (y z)))
    (chosen : ∀ a b, t a b → ∃ z, test z ∧
      ((a = .inl (x z) ∧ b = .inr (y z)) ∨ (b = .inl (x z) ∧ a = .inr (y z))))
    (passes : Passes 2 e t)
    (uniform : ∀ z, x z ≠ i → f z = c (x z))
    (quiet : ∀ z, test z ∨ x z = i → y z ≠ j → f z = f (r (y z)))
    (k : ℕ) (bad : Diff y r f k) : k = j := by
  sorry

theorem marked {L : Type} (y : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (z : L) (h : f z ≠ f (r (y z))) : Diff y r f (y z) := by
  sorry

theorem unique {L : Type} (x : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (i j : ℕ) (a : Split x r f i) (b : Split x r f j) : i = j := by
  sorry

theorem away {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i : ℕ) (a : Split x r f i) (b : Split x r g i) (eq : f ∘ r = g ∘ r)
    (z : L) (ne : x z ≠ i) : f z = g z := by
  sorry

theorem expand {L : Type} (a : L → ℤ) (s : Finset L) (l u : ℤ) :
    ∑ z ∈ s, sep l u (a z) =
    4 * (∑ z ∈ s, a z ^ 2) + (4 - 4*l - 4*u) * (∑ z ∈ s, a z) +
      s.card * ((1-2*l)*(1-2*u)) := by
  sorry

theorem interval {L : Type} [DecidableEq L] (a : L → ℤ) (s t : Finset L) (l u : ℤ)
    (le : l ≤ u) (cut : ∀ z ∈ s ∪ t, z ∈ s ↔ l ≤ a z ∧ a z < u)
    (eq : Moment a s = Moment a t) : s = t := by
  sorry

theorem compare {L : Type} [Fintype L] (x y : L → ℕ) (r t : ℕ → L) (a : L → ℤ)
    (f g : L → Bool) (i j k m : ℕ)
    (fx : Split x r f i) (fy : Split y t f j)
    (gx : Split x r g k) (gy : Split y t g m)
    (l u : ℤ) (le : l ≤ u)
    (shape : ∀ z, x z = i → y z = j → (f z = true ↔ l ≤ a z ∧ a z < u)) :
    Key univ x y r t a i j f = Key univ x y r t a k m g ↔ f = g := by
  sorry

theorem discard {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i j k : ℕ) (di : Diff x r f i) (dj : Diff x r f j) (ne : i ≠ j)
    (other : Split x r g k) : f ≠ g := by
  sorry

theorem refine {V : Type} (c word id : V → ℕ)
    (joint : ∀ a b, id a = id b ↔ (c a, word a) = (c b, word b))
    (a b : V) : id a = id b ↔ c a = c b ∧ word a = word b := by
  sorry

theorem multiplicity {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) (v : V) (w : W) (shared : a v = b w) :
    min (s.filter fun i => a i = a v).card (t.filter fun j => b j = b w).card =
    min (s.filter fun i => x i = x v).card (t.filter fun j => y j = y w).card := by
  sorry

theorem distance {C : Type} (s : Finset C) (x y : C → ℕ) :
    (∑ z ∈ s, (x z - y z + (y z - x z))) + 2 * (∑ z ∈ s, min (x z) (y z)) =
    (∑ z ∈ s, x z) + ∑ z ∈ s, y z := by
  sorry

theorem orthogonal {A B D : Type} (left : A → D → Bool) (right : B → D → Bool)
    (full : A → Prop)
    (paths : ∀ i, full i ↔ ∀ j, ∃ k, left i k = true ∧ right j k = true) :
    (∃ i j, ∀ k, left i k = false ∨ right j k = false) ↔ ¬ ∀ i, full i := by
  sorry

end DirectRFChallenge
