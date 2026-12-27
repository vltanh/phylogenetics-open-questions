module

public import SequenceQuartets.SampleDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

/-- False positive and false negative rates, respectively. -/
def Rates (u v : X → ℝ) : Prop :=
  ∀ x, 0 ≤ u x ∧ 0 ≤ v x ∧ u x + v x < 1

def emission (u v : X → ℝ) (x : X) (truth y : Bool) : ℝ :=
  if truth then (if y then 1 - v x else v x) else (if y then u x else 1 - u x)

def marked (N : RootedNetwork V E X) (d : N.ParentChoice × V) (x : X) : Bool :=
  decide (x ∈ N.displayedCluster d.1 d.2)

/-- A single ancestral change on a parent-choice tree, followed by independent reading errors. -/
def markerLaw (N : RootedNetwork V E X) (θ : N.ParentChoice × V → ℝ) (u v : X → ℝ)
    (y : X → Bool) : ℝ :=
  ∑ d, θ d * ∏ x, emission u v x (marked N d x) (y x)

def raw (u v : X → ℝ) (y : X → Bool) (a b c : X) : ℝ :=
  ((if y a then 1 else 0) - u a) * ((if y b then 1 else 0) - u b) *
    ((if y c then 0 else 1) - v c)

def markerScore (u v : X → ℝ) (y : X → Bool) (a b c : X) : ℝ :=
  (1 + raw u v y a b c) / 2

def markerMean (N : RootedNetwork V E X) (θ : N.ParentChoice × V → ℝ) (u v : X → ℝ)
    (a b c : X) : ℝ :=
  ∑ y, markerLaw N θ u v y * markerScore u v y a b c

def attenuation (u v : X → ℝ) (a b c : X) : ℝ :=
  (1-u a-v a) * (1-u b-v b) * (1-u c-v c)

def mass (N : RootedNetwork V E X) (θ : N.ParentChoice × V → ℝ) (a b c : X) : ℝ :=
  ∑ d, if {a,b} ⊆ N.displayedCluster d.1 d.2 ∧ c ∉ N.displayedCluster d.1 d.2 then θ d else 0

structure MarkerSample (P : Measure Ω) (N : RootedNetwork V E X) (θ : N.ParentChoice × V → ℝ)
    (u v : X → ℝ) (Y : I → Ω → X → Bool) : Prop where
  rates : Rates u v
  positive : ∀ d, 0 < θ d
  unit : ∑ d, θ d = 1
  measured : ∀ i, Measurable (Y i)
  independent : iIndepFun Y P
  law : ∀ (i : I) (f : (X → Bool) → ℝ),
    (∫ z, f (Y i z) ∂P) = ∑ y, markerLaw N θ u v y * f y

def markerData (u v : X → ℝ) (Y : I → Ω → X → Bool) (i : I) (z : Ω) : X → X → X → ℝ :=
  markerScore u v (Y i z)

def markerCall (r : ℝ) (S : X → X → X → ℝ) (Q : Finset X) (c : X) : Prop :=
  ∃ a b, Q = {a,b} ∧ 1/2 + r < S a b c

def markerMargin (N : RootedNetwork V E X) (θ : N.ParentChoice × V → ℝ) (u v : X → ℝ) (r : ℝ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → supports N {a,b} c →
    4*r < attenuation u v a b c * mass N θ a b c

end SequenceQuartets
