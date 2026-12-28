module

public import OrderedDisplays.NetworkModel
public import OrderedDisplays.QuartetModel
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network



open Quartet

def attenuation (d : ℝ) : ℝ := Real.exp (-2*d)

abbrev Column (X : Type) := Bool × (X → Bool)
abbrev Flips (V : Type) := Bool × Bool × (V → Bool)

open scoped Classical in
def symbol (z : ℝ) : Bool := decide (z = -1)

variable {X V : Type}

def passes (p : Route X) (u : Node X) : Prop := ∃ a, (u,a) ∈ p

open scoped Classical in
def active (p : Route X) (u : Node X) : Bool := decide (passes p u)

def switched (b f : Bool) : ℝ := if b then sign f else 1

def switchFactor (b : Bool) (z : ℝ) : ℝ := if b then z else 1

namespace Net
variable (N : Net X V)

def Tracks (R : N.Space → X → Route X) : Prop :=
  ∀ s x, Path (N.selected s) (some (.inl x)) (R s x)

def edgeSignal (s : N.Space) (v : V) : ℝ :=
  attenuation ((experiment (N.tree v)).output (s v)).2

variable [Fintype V]

def spin (p : Route X) (z : V → Bool) :=
  ∏ v, switched (active p (N.tag v)) (z v)

/-- The reference taxon is reached directly from the root with attenuation t. -/
def sample (t : N.Space → X → Route X) (s : N.Space) (z : Flips V) : Column X :=
  (Bool.xor z.1 z.2.1, fun x => Bool.xor z.1 (symbol (N.spin (t s x) z.2.2)))

def weight (k : ℝ) (s : N.Space) (z : Flips V) : ℝ :=
  spinMass 0 z.1 * spinMass k z.2.1 * ∏ v, spinMass (N.edgeSignal s v) (z.2.2 v)

variable [DecidableEq V] [Fintype X] [DecidableEq X]

def emission (k : ℝ) (R : N.Space → X → Route X) (s : N.Space) (a : Column X) :=
  ∑ z, N.weight k s z * atom a (N.sample R s z)

def siteData (k : ℝ) (R : N.Space → X → Route X) :=
  N.chain.law (N.emission k R)

end Net

end Network

end OrderedDisplays
