module
public import ClockRegions.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

def law (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def affinity (p q : X → ℝ) := ∑ x, Real.sqrt (p x) * Real.sqrt (q x)

def addNoise (d : ℝ) (p : X → ℝ) (x : X) := p x + d^2

def weight (p q : X → ℝ) (x : X) := Real.sqrt (q x) / Real.sqrt (p x)

def expect (p f : X → ℝ) := ∑ x, p x * f x

structure Family (X : Type) [Fintype X] where
  laws : Set (X → ℝ)
  someLaw : laws.Nonempty
  closedBounded : IsCompact laws
  convex : Convex ℝ laws
  valid : ∀ p ∈ laws, law p

def AffBound (A B : Family X) (r : ℝ) :=
  ∀ p ∈ A.laws, ∀ q ∈ B.laws, affinity p q ≤ r

def errors (A B : Family X) (r : ℝ) (acceptB : X → Prop) :=
  (∀ p ∈ A.laws, eventMass p acceptB ≤ r) ∧
  (∀ q ∈ B.laws, eventMass q (fun x => ¬ acceptB x) ≤ r)

def supported (A : Family X) (g : X → ℝ) (r : ℝ) :=
  ∀ p ∈ A.laws, expect p g ≤ r

end ClockRegions
