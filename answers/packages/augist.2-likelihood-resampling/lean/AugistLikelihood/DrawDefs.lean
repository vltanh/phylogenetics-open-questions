module

public import AugistLikelihood.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace AugistLikelihood

/-- The zero row is reported separately from the topology labels. -/
def reported {C T : Type*} [Fintype C] [DecidableEq T] (label : C → T)
    (row : C → ℝ) (result : Option T) : ℝ :=
  if 0 < scorePeak row then
    match result with
    | some t => tieWeight label row t
    | none => 0
  else if result = none then 1 else 0

/-- Maximizers and feasibility for every possible continuation. -/
def agrees {C : Type*} [Fintype C] [DecidableEq C] (a b : C → ℝ) : Prop :=
  ∀ w : C → ℝ, (∀ i, 0 ≤ w i) →
    ((0 < scorePeak (multiply a w)) ↔ (0 < scorePeak (multiply b w))) ∧
    winningTopologies id (multiply a w) = winningTopologies id (multiply b w)

structure Rows (C : Type*) where
  support : Finset (C → ℝ)
  weight : (C → ℝ) → ℝ

structure Locus (C G : Type*) [Fintype G] where
  row : G → C → ℝ
  mass : G → ℝ
  rowNonneg : ∀ g c, 0 ≤ row g c
  massNonneg : ∀ g, 0 ≤ mass g
  total : (∑ g, mass g) = 1

variable {C G : Type*} [Fintype G]

def regroup {I : Type*} (s : Finset I) (p : I → ℝ) (v : I → C → ℝ) : Rows C where
  support := s.image fun i => normalize (v i)
  weight w := ∑ i ∈ s, if normalize (v i) = w then p i else 0

def expectRows (d : Rows C) (f : (C → ℝ) → ℝ) : ℝ :=
  ∑ a ∈ d.support, d.weight a * f a

def convolve (left right : Rows C) : Rows C :=
  regroup (left.support ×ˢ right.support) (fun p => left.weight p.1 * right.weight p.2)
    (fun p => multiply p.1 p.2)

def compact : List (Locus C G) → Rows C
  | [] => ⟨{fun _ => 1}, fun _ => 1⟩
  | l :: ls => convolve (regroup univ l.mass l.row) (compact ls)

def rawDraw : List (Locus C G) → ((C → ℝ) → ℝ) → ℝ
  | [], f => f (fun _ => 1)
  | l :: ls, f => ∑ g, l.mass g * rawDraw ls (fun b => f (multiply (l.row g) b))

end AugistLikelihood
