module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace ParityTree
open Finset

abbrev Cube := Bool × Bool × Bool

abbrev Table := Cube → ℝ

structure Factor where
  x : Bool → ℝ
  y : Bool → ℝ
  z : Bool → ℝ
  hx : ∀ i, 0 ≤ x i
  hy : ∀ i, 0 ≤ y i
  hz : ∀ i, 0 ≤ z i

def term (p : Factor) (s : Cube) := p.x s.1 * p.y s.2.1 * p.z s.2.2

def Three (q : Table) :=
  ∃ u v w : Factor, ∀ s, q s = term u s + term v s + term w s

def oddAt (s : Cube) : Bool := (s.1 ^^ s.2.1) ^^ s.2.2

def high (ρ : ℝ) := (1 + ρ) / 8

def low (ρ : ℝ) := (1 - ρ) / 8

def noisy (ρ : ℝ) (s : Cube) := if oddAt s then low ρ else high ρ

def error {α : Type} [Fintype α] (p q : α → ℝ) := ∑ s, |p s - q s|

def flipX (s : Cube) : Cube := (!s.1, s.2)

def flipY (s : Cube) : Cube := (s.1, !s.2.1, s.2.2)

def flipZ (s : Cube) : Cube := (s.1, s.2.1, !s.2.2)

def delta (u v : Bool → ℝ) (i : Bool) := u i * v (!i) - u (!i) * v i

def Good (a x y xy : ℝ) : Prop := x*y ≤ a*xy

def Face (q : Table) (s : Cube) : Prop :=
  Good (q s) (q (flipX s)) (q (flipY s)) (q (flipX (flipY s))) ∨
  Good (q s) (q (flipX s)) (q (flipZ s)) (q (flipX (flipZ s))) ∨
  Good (q s) (q (flipY s)) (q (flipZ s)) (q (flipY (flipZ s)))

def projection {α : Type} [Fintype α] (f : α → Cube) (p : α → ℝ) (s : Cube) :=
  ∑ a, if f a = s then p a else 0

def near (ρ r : ℝ) (s : Cube) :=
  noisy ρ s + if s = (false,false,false) then -r else
    if s = (false,false,true) ∨ s = (false,true,false) then r/2 else 0

def noiseMass {α : Type} (f : α → Bool) (p : α → ℝ) (a : ℝ) (s : α × Bool) :=
  p s.1 * (if f s.1 = s.2 then 1-a else a)

def chooseLabel {α : Type} (q : α × Bool → ℝ) (x : α) : Bool :=
  decide (q (x,false) < q (x,true))

def mistakes {α : Type} [Fintype α] (p : α → ℝ) (f g : α → Bool) :=
  ∑ x, if g x = f x then 0 else p x

def advance (state : Bool × Bool) (step : Bool × Bool) : Bool × Bool :=
  (step.2, state.2 ^^ (step.1 && step.2))

def parity : List (Bool × Bool) → Bool
  | [] => false
  | b :: l => (b.1 && b.2) ^^ parity l

def chain (s : Bool × Bool) : List (Bool × Bool) → List Bool × Bool
  | [] => ([],s.2)
  | b :: l => let u := advance s b
              let r := chain u l
              (u.1 :: r.1,r.2)

variable {A B C : Type}

def block (f : A → Bool) (g : B → Bool) (h : C → Bool) (s : A × B × C) : Cube :=
  (f s.1,g s.2.1,h s.2.2)

def fibre [Fintype A] (f : A → Bool) (x : A → ℝ) (i : Bool) :=
  ∑ a, if f a = i then x a else 0

def volume (x : A → ℝ) (y : B → ℝ) (z : C → ℝ) (s : A × B × C) :=
  x s.1 * y s.2.1 * z s.2.2

def branches (q : A × B × C → ℝ) :=
  ∃ (x : Fin 3 → A → ℝ) (y : Fin 3 → B → ℝ) (z : Fin 3 → C → ℝ),
    (∀ i a, 0 ≤ x i a) ∧ (∀ i b, 0 ≤ y i b) ∧ (∀ i c, 0 ≤ z i c) ∧
    ∀ s, q s = volume (x 0) (y 0) (z 0) s + volume (x 1) (y 1) (z 1) s +
      volume (x 2) (y 2) (z 2) s

def liftTable (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ) (p : Table) (s : A × B × C) :=
  volume x y z s * (8 * p (block f g h s))

def target (ρ : ℝ) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ) := liftTable f g h x y z (noisy ρ)

end ParityTree

namespace ParityTreeChallenge
open ParityTree Finset

theorem chain_output (s : Bool × Bool) (steps : List (Bool × Bool)) :
    chain s steps = (steps.map Prod.snd,s.2 ^^ parity steps) := by
  sorry

theorem predictor {α : Type} [Fintype α] (f : α → Bool) (p : α → ℝ)
    (a : ℝ) (q : α × Bool → ℝ) :
    (1-2*a) * mistakes p f (chooseLabel q) ≤ error (noiseMass f p a) q := by
  sorry

theorem clean_risk {α : Type} [Fintype α] (f : α → Bool) (p : α → ℝ)
    (a ε : ℝ) (h : a < 1/2) (q : α × Bool → ℝ)
    (e : error (noiseMass f p a) q ≤ (1-2*a)*ε) :
    mistakes p f (chooseLabel q) ≤ ε := by
  sorry

theorem face_test (q : Table) (h : Three q) : ∃ s, oddAt s = true ∧ Face q s := by
  sorry

theorem cube_bound (ρ : ℝ) (p : 0 ≤ ρ) (q : Table) (m : (∑ s, q s) = 1)
    (h : Three q) : ρ ≤ error (noisy ρ) q ^ 2 + 2 * error (noisy ρ) q := by
  sorry

theorem projected_bound {α : Type} [Fintype α] (ρ : ℝ) (hρ : 0 ≤ ρ) (p q : α → ℝ)
    (m : (∑ s, q s) = 1) (f : α → Cube) (a : projection f p = noisy ρ)
    (b : Three (projection f q)) : ρ ≤ error p q ^ 2 + 2 * error p q := by
  sorry

theorem near_three (ρ r : ℝ) (h : 0 ≤ r) (e : ρ = 4*r + 4*r^2) (u : ρ ≤ 1) :
    Three (near ρ r) := by
  sorry

theorem near_total (ρ r : ℝ) : (∑ s, near ρ r s) = 1 := by
  sorry

theorem near_error (ρ r : ℝ) (h : 0 ≤ r) : error (noisy ρ) (near ρ r) = 2*r := by
  sorry

theorem sharp (ρ : ℝ) (l : 0 ≤ ρ) (u : ρ ≤ 1) :
    (∃ q : Table, Three q ∧ (∑ t, q t) = 1 ∧ error (noisy ρ) q = Real.sqrt (1+ρ) - 1) ∧
    (∀ q : Table, Three q → (∑ t, q t) = 1 → Real.sqrt (1+ρ) - 1 ≤ error (noisy ρ) q) := by
  sorry

theorem project_three {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (q : A × B × C → ℝ) (m : branches q) : Three (projection (block f g h) q) := by
  sorry

theorem project_target {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (ρ : ℝ) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2) :
    projection (block f g h) (target ρ f g h x y z) = noisy ρ := by
  sorry

theorem branch_bound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (ρ : ℝ) (l : 0 ≤ ρ) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2)
    (q : A × B × C → ℝ) (m : (∑ a, q a) = 1) (t : branches q) :
    Real.sqrt (1+ρ) - 1 ≤ error (target ρ f g h x y z) q := by
  sorry

theorem lift_error {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (X : ∀ a, 0 ≤ x a) (Y : ∀ b, 0 ≤ y b) (Z : ∀ c, 0 ≤ z c)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2)
    (p q : Table) :
    error (liftTable f g h x y z p) (liftTable f g h x y z q) = error p q := by
  sorry

theorem branch_attain {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (ρ : ℝ) (l : 0 ≤ ρ) (r : ρ ≤ 1)
    (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (X : ∀ a, 0 ≤ x a) (Y : ∀ b, 0 ≤ y b) (Z : ∀ c, 0 ≤ z c)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2) :
    ∃ q : A × B × C → ℝ, branches q ∧ (∑ a, q a) = 1 ∧
      error (target ρ f g h x y z) q = Real.sqrt (1+ρ) - 1 := by
  sorry

end ParityTreeChallenge
