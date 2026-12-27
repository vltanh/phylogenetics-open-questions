module

public import GallCoverage.Model
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

/-- Position of an ordinary port with respect to a fixed ordinary pivot. -/
inductive Zone
  | early
  | late
  | across
  deriving DecidableEq

/-- Coordinates refer to the pairs hybrid-pivot, hybrid-port and pivot-port. -/
structure Trio where
  hp : ℝ
  hy : ℝ
  py : ℝ

noncomputable def resolution (a b c : ℝ) : Trio :=
  let low := (1-a-b-c)/3
  ⟨low+a,low+b,low+c⟩

def Trio.strict (p : Trio) : Prop :=
  (p.hp < p.hy ∧ p.hp < p.py) ∨ (p.hy < p.hp ∧ p.hy < p.py) ∨
    (p.py < p.hp ∧ p.py < p.hy)

noncomputable def Trio.zone (p : Trio) : Zone :=
  if p.hy < p.hp ∧ p.hy < p.py then .early
  else if p.hp < p.hy ∧ p.hp < p.py then .late
  else .across

noncomputable def Trio.signal (p : Trio) : ℝ :=
  match p.zone with
  | .early => p.py-p.hy
  | .late => p.hy-p.hp
  | .across => p.hy-p.py

structure PivotLaw (X : Type*) where
  q : ℝ
  pivot : ℝ
  zone : X → Zone
  depth : X → ℝ
  qlo : 0 < q
  qhi : q < 1
  plo : 0 < pivot
  phi : pivot < 1
  dlo : ∀ x, 0 < depth x
  dhi : ∀ x, depth x < 1
  early : ∀ x, zone x = .early → depth x < pivot
  late : ∀ x, zone x = .late → pivot < depth x
  injective : ∀ x y, zone x = zone y → depth x = depth y → x = y

variable {X : Type*}

noncomputable def PivotLaw.law (s : PivotLaw X) (x : X) : Trio :=
  let v := s.depth x
  match s.zone x with
  | .early => resolution (s.q*((s.pivot-v)/(1-v))) 0 ((1-s.q)*v)
  | .late => resolution 0 (s.q*((v-s.pivot)/(1-s.pivot))) ((1-s.q)*s.pivot)
  | .across => resolution (s.q*s.pivot) ((1-s.q)*v) 0

def PivotLaw.same (a b : PivotLaw X) : Prop :=
  a.zone = b.zone ∧ ∀ x y, a.zone x = a.zone y →
    (a.depth x < a.depth y ↔ b.depth x < b.depth y)

end GallCoverageDraft
