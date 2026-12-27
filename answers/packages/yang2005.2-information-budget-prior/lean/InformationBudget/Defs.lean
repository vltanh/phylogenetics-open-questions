import Mathlib

open scoped BigOperators
open Filter

noncomputable section

namespace InformationBudget

abbrev Mass (X : Type*) := X → ℝ

def probability {X : Type*} [Fintype X] (p : Mass X) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def positiveMass {X : Type*} [Fintype X] (p : Mass X) : Prop :=
  probability p ∧ ∀ x, 0 < p x

def fisher {X : Type*} [Fintype X] (p g : Mass X) : ℝ :=
  ∑ x, (g x)^2 / p x

def channel {X Y : Type*} [Fintype X] (k : X → Y → ℝ) (p : Mass X) : Mass Y :=
  fun y => ∑ x, k x y * p x

def stochastic {X Y : Type*} [Fintype Y] (k : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ k x y) ∧ ∀ x, (∑ y, k x y) = 1

def tips {L E G : Type*} [AddCommGroup G] (paths : L → Finset E)
    (root : G) (increments : E → G) (l : L) : G :=
  root + ∑ e ∈ paths l, increments e

def addNoise {E G : Type*} [DecidableEq E] [Add G] (increments : E → G) (e : E)
    (shift : G) : E → G :=
  fun f => if f = e then increments f + shift else increments f

def tv {X : Type*} [Fintype X] (p q : Mass X) : ℝ :=
  (∑ x, |p x - q x|) / 2

def rootDistance {X : Type*} [Fintype X] (p q : Mass X) : ℝ :=
  Real.sqrt (∑ x, (Real.sqrt (p x) - Real.sqrt (q x))^2)

def iid {X : Type*} (n : ℕ) (p : Mass X) : Mass (Fin n → X) :=
  fun xs => ∏ i, p (xs i)

def mix {T X : Type*} [Fintype T] (w : Mass T) (m : T → Mass X) : Mass X :=
  fun x => ∑ t, w t * m t x

def posterior {T X : Type*} [Fintype T] (w : Mass T) (m : T → Mass X)
    (x : X) : Mass T :=
  fun t => w t * m t x / mix w m x

def scale (c : ℝ) (n q : ℕ) (gamma information : ℝ) : ℝ :=
  c * Real.rpow (n : ℝ) (-gamma) / ((q : ℝ) * Real.sqrt information)

end InformationBudget
