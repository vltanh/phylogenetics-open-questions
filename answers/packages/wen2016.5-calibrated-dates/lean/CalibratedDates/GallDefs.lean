module

public import CalibratedDates.Core
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory Real

/-- A hybrid population joins one of two parents before their root.
The model clock has Kingman pair rate one. -/
structure Gall where
  root : ℝ
  left : ℝ
  right : ℝ
  join : ℝ
  share : ℝ
  compression : ℝ

structure Allowed (p : Gall) : Prop where
  young : 0 < p.join
  leftAge : p.join < p.left
  rightAge : p.join < p.right
  leftRoot : p.left < p.root
  rightRoot : p.right < p.root
  split : 0 < p.share
  interior : p.share < 1
  factor : 0 < p.compression
  atMost : p.compression < 1

/-- First meeting at t followed by an exponential wait. -/
def meet (β t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0:ℝ), exp (-u) * f (β*(t+u))

def before (β τ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ u in (0:ℝ)..τ, exp (-u) * f (β*u)

def splitChance (g : ℝ) : ℝ := 2*g*(1-g)

def sister (β r t g : ℝ) (f : ℝ → ℝ) : ℝ :=
  g*meet β t f + (1-g)*meet β r f

/-- If the hybrid samples survive to the join they may choose distinct parental sides. -/
def twin (β r τ g : ℝ) (f : ℝ → ℝ) : ℝ :=
  before β τ f + exp (-τ) *
    ((1-splitChance g)*meet β τ f + splitChance g*meet β r f)

inductive Pair where
  | parents
  | first
  | second
  | both
deriving Fintype, DecidableEq

def pairLaw (p : Gall) (j : Pair) (f : ℝ → ℝ) : ℝ :=
  match j with
  | .parents => meet p.compression p.root f
  | .first => sister p.compression p.root p.left p.share f
  | .second => sister p.compression p.root p.right (1-p.share) f
  | .both => twin p.compression p.root p.join p.share f

def laplace (s : ℕ) (x : ℝ) := exp (-(s:ℝ) * max 0 x)

def moment (p : Gall) (j : Pair) (s : ℕ) : ℝ := pairLaw p j (laplace s)

def stamp (β t : ℝ) := exp (-β*t)

def affineMoment (β r t g : ℝ) (s : ℕ) :=
  g*stamp β t ^ s + (1-g)*stamp β r ^ s

def delay (β r τ g : ℝ) :=
  splitChance g * exp (-τ) * (stamp β τ - stamp β r)

def agrees (p q : Gall) : Prop := ∀ j : Pair, ∀ s ∈ ({1,2} : Finset ℕ), moment p j s = moment q j s

end CalibratedDates
