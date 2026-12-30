module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

set_option autoImplicit false

/-!
# Tropical Fréchet means on phylogenetic trees

Pair coordinates are taken modulo addition of a constant. Radius is the maximum
minus the minimum. Loss is squared radius of a difference and samples use sums.
The four-point condition is membership in a finite union of cones. Elementary
tangents test derivatives and ties on a cone. Feasible stationary contact
systems give all minimum radii and describe the entire sample mean set.
For a fixed tree, persistence tests compare population minima across cones
and examine directional scores whose expectation vanishes. Eventual empirical
uniqueness allows an atom at the tree. Strict scores yield perturbation
budgets and a global margin at a unique mean. Radial lower bounds give a
variance inequality and finite sampling estimates at a prescribed radius.
On the full four-point space, a pendant shift moves a mean by any prescribed
distance. A sufficiently distant contaminant of any positive mass can force
the whole mean set outside any given ball.
For clock trees, active cuts and balanced allocations test optimality.
Implications detect ties and zero scores. Label invariance forces the star
with sharp ambient and rooted constants attained by finite orbits.
-/

@[expose] public noncomputable section
namespace StarStickinessDraft
open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

/- Model and loss -/
section
abbrev LeafPair (X : Type*) := {p : Finset X // p.card = 2}

noncomputable def pairOf {X : Type*} [DecidableEq X] (x y : X) (h : x ≠ y) :
    LeafPair X :=
  ⟨{x, y}, by simp [h]⟩

noncomputable def Radius {E : Type*} (y : E → ℝ) : ℝ :=
  sSup (Set.range y) - sInf (Set.range y)

noncomputable def MinimumSet {E : Type*} [Fintype E] (y : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∀ f, y e ≤ y f

noncomputable def MaximumSet {E : Type*} [Fintype E] (y : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∀ f, y f ≤ y e

noncomputable def RayDifference {E : Type*} [Fintype E] [DecidableEq E]
    (y : E → ℝ) (w : Finset E) : ℝ := by
  classical
  exact (if (MaximumSet y ∩ w).Nonempty then 1 else 0) -
    (if MinimumSet y ⊆ w then 1 else 0)

def Ultra {X : Type*} [DecidableEq X] (y : LeafPair X → ℝ) : Prop :=
  ∀ (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    y (pairOf a c hac) ≤ max (y (pairOf a b hab)) (y (pairOf b c hbc))

def PairConnected {X : Type*} [DecidableEq X] (w : Finset (LeafPair X)) (a b : X) : Prop :=
  ∃ e ∈ w, a ∈ e.val ∧ b ∈ e.val

noncomputable def ConnectedCompletion {X : Type*} [Fintype X] [DecidableEq X]
    (w : Finset (LeafPair X)) : Finset (LeafPair X) := by
  classical
  exact Finset.univ.filter fun e =>
    ∀ a ∈ e.val, ∀ b ∈ e.val, Relation.ReflTransGen (PairConnected w) a b

def PartitionSet {X : Type*} [Fintype X] [DecidableEq X]
    (w : Finset (LeafPair X)) : Prop :=
  ConnectedCompletion w = w

noncomputable def SampleSlope {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E) : ℝ :=
  ∑ i, weight i * Radius (data i) * RayDifference (data i) w

noncomputable def SampleLoss {I E : Type*} [Fintype I]
    (weight : I → ℝ) (data : I → E → ℝ) (u : E → ℝ) : ℝ :=
  ∑ i, weight i * Radius (fun e => u e - data i e) ^ 2

def PositiveAllocation {I E : Type*} [Fintype I] [Fintype E]
    (weight : I → ℝ) (data : I → E → ℝ) : Prop :=
  ∃ a b : I → E → ℝ,
    (∀ i e, 0 ≤ a i e ∧ 0 ≤ b i e) ∧
    (∀ i e, e ∉ MinimumSet (data i) → a i e = 0) ∧
    (∀ i e, e ∉ MaximumSet (data i) → b i e = 0) ∧
    (∀ i, (∑ e, a i e) = weight i * Radius (data i)) ∧
    (∀ i, (∑ e, b i e) = weight i * Radius (data i)) ∧
    ∀ e, (∑ i, a i e) = ∑ i, b i e

def ImplicationsClosed {I X : Type*} [Fintype X] [DecidableEq X]
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (w : Finset (LeafPair X)) : Prop :=
  ∀ i, 0 < weight i → 0 < Radius (data i) →
    (MaximumSet (data i) ∩ w).Nonempty → MinimumSet (data i) ⊆ w

noncomputable def relabelPair {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (e : LeafPair X) : LeafPair X :=
  ⟨e.val.map p.toEmbedding, by simpa using e.property⟩

noncomputable def relabel {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (y : LeafPair X → ℝ) : LeafPair X → ℝ :=
  fun e => y (relabelPair p e)

noncomputable def PopulationLoss {E : Type*}
    (law : Measure (E → ℝ)) (u : E → ℝ) : ℝ :=
  ∫ y, Radius (fun e => u e - y e) ^ 2 ∂law
end

/- Cut scores and active triangles -/
section
variable {I E X : Type*} [Fintype I] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]

def lo (u : E → ℝ) : ℝ := sInf (Set.range u)

def hi (u : E → ℝ) : ℝ := sSup (Set.range u)

def ray (w : Finset E) (t : ℝ) (e : E) : ℝ := if e ∈ w then -t else 0

def rayQuadratic (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E) : ℝ :=
  ∑ i, weight i * RayDifference (data i) w ^ 2

def residual (y z : E → ℝ) : E → ℝ := fun e => y e - z e

def centered (data : I → E → ℝ) (z : E → ℝ) (i : I) : E → ℝ := residual (data i) z

def activeRule (z : E → ℝ) (w : Finset E) (e f g : E) : Prop :=
  z e = max (z f) (z g) → e ∉ w →
    (z f = z e ∧ f ∉ w) ∨ (z g = z e ∧ g ∉ w)

def active (z : LeafPair X → ℝ) (w : Finset (LeafPair X)) : Prop :=
  ∀ a b c (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    activeRule z w (pairOf a c hac) (pairOf a b hab) (pairOf b c hbc)

def optimal (weight : I → ℝ) (data : I → LeafPair X → ℝ) (z : LeafPair X → ℝ) : Prop :=
  ∀ u, Ultra u → SampleLoss weight data z ≤ SampleLoss weight data u

def closedUnder (arcs : E → E → Prop) (w : Finset E) : Prop :=
  ∀ e ∈ w, ∀ f, arcs e f → f ∈ w

def propagate (z : LeafPair X → ℝ) (arcs : LeafPair X → LeafPair X → Prop)
    (w : Finset (LeafPair X)) : Finset (LeafPair X) :=
  univ.filter fun e => e ∈ w ∨ (∃ f ∈ w, arcs f e) ∨
    ∃ (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c), e = pairOf a c hac ∧
      ¬activeRule z w e (pairOf a b hab) (pairOf b c hbc)

def hull (z : LeafPair X → ℝ) (arcs : LeafPair X → LeafPair X → Prop)
    (w : Finset (LeafPair X)) : Finset (LeafPair X) :=
  (propagate z arcs)^[Fintype.card (LeafPair X)] w

def sampleArcs (weight : I → ℝ) (data : I → E → ℝ) (e f : E) : Prop :=
  ∃ i, 0 < weight i ∧ 0 < Radius (data i) ∧ e ∈ MaximumSet (data i) ∧ f ∈ MinimumSet (data i)

def cutValue (w : Finset E) (y : E → ℝ) : ℝ :=
  Radius y * RayDifference y w

def expectedSlope (law : Measure (E → ℝ)) (w : Finset E) : ℝ :=
  ∫ y, cutValue w y ∂law

def feasibleHull (z : LeafPair X → ℝ) := hull z (fun _ _ => False)

def lawOptimal (law : Measure (LeafPair X → ℝ)) (z : LeafPair X → ℝ) : Prop :=
  ∀ u, Ultra u → PopulationLoss law z ≤ PopulationLoss law u

def lawArcs (law : Measure (E → ℝ)) (e f : E) : Prop :=
  ¬ ∃ t : ℝ, 0 < t ∧ ∀ᵐ y ∂law, y e - y f + t ≤ Radius y

def atomSet (z : E → ℝ) := {y : E → ℝ | Radius (y-z) = 0}

def cutScore (z : E → ℝ) (w : Finset E) (y : E → ℝ) := cutValue w (y-z)

def persistent (law : Measure (LeafPair X → ℝ)) (z : LeafPair X → ℝ) : Prop :=
  ∀ w, active z w →
    0 < expectedSlope (law.map fun y => y-z) w ∨ ∀ᵐ y ∂law, cutScore z w y = 0

def sharp (law : Measure (LeafPair X → ℝ)) (z : LeafPair X → ℝ) : Prop :=
  ∀ w, active z w → w.Nonempty → w ≠ univ → 0 < expectedSlope (law.map fun y => y-z) w

def empirical (x : ℕ → LeafPair X → ℝ) (m : ℕ) (z : LeafPair X → ℝ) : Prop :=
  optimal (fun _ : Fin m => 1) (fun i : Fin m => x i.val) z

def identified (x : ℕ → LeafPair X → ℝ) (m : ℕ) (z : LeafPair X → ℝ) : Prop :=
  empirical x m z ∧ ¬ ∃ u, Ultra u ∧ 0 < Radius (u-z) ∧
    SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) u =
    SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) z

structure Balanced (weight : I → ℝ) (data a b : I → E → ℝ) : Prop where
  nonneg : ∀ i e, 0 ≤ a i e ∧ 0 ≤ b i e
  low : ∀ i e, e ∉ MinimumSet (data i) → a i e = 0
  high : ∀ i e, e ∉ MaximumSet (data i) → b i e = 0
  massA : ∀ i, (∑ e, a i e) = weight i * Radius (data i)
  massB : ∀ i, (∑ e, b i e) = weight i * Radius (data i)
  balance : ∀ e, (∑ i, a i e) = ∑ i, b i e

def tightArcs (data a b : I → E → ℝ) (e f : E) : Prop :=
  ∃ i, (0 < a i e ∧ f ∈ MinimumSet (data i)) ∨ (e ∈ MaximumSet (data i) ∧ 0 < b i f)

def envelope (data : I → E → ℝ) (u : E → ℝ) (e : E) : ℝ :=
  hi fun i => data i e + lo (u - data i)

def projection (data : I → E → ℝ) (u : E → ℝ) (e : E) : ℝ :=
  envelope data u e - lo (envelope data u)
end

/- Four-point trees and cone tests -/
section
abbrev Facet (E : Type*) := E × E × E × E
abbrev Fan (E : Type*) := Finset (Finset (Facet E))

variable {E I X : Type*} [DecidableEq X] [Fintype X] [Fintype E] [Fintype I]

def gap (q : Facet E) (u : E → ℝ) : ℝ :=
  u q.1 + u q.2.1 - u q.2.2.1 - u q.2.2.2

def fits (C : Finset (Facet E)) (u : E → ℝ) : Prop :=
  ∀ q ∈ C, 0 ≤ gap q u

def onFan (G : Fan E) (u : E → ℝ) : Prop := ∃ C ∈ G, fits C u

def along (z d : E → ℝ) (t : ℝ) : E → ℝ := fun e => z e + t * d e

def tangent (C : Finset (Facet E)) (z d : E → ℝ) : Prop :=
  fits C z ∧ ∀ q ∈ C, gap q z = 0 → 0 ≤ gap q d

def incident (G : Fan E) (z d : E → ℝ) : Prop := ∃ C ∈ G, tangent C z d

def fourPoint (y : LeafPair X → ℝ) : Prop :=
  ∀ (a b c d : X) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d),
    y (pairOf a b hab) + y (pairOf c d hcd) ≤
      max (y (pairOf a c hac) + y (pairOf b d hbd))
        (y (pairOf a d had) + y (pairOf b c hbc))

def quartetCover (C : Finset (Facet (LeafPair X))) : Prop :=
  ∀ (a b c d : X) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d),
    (pairOf a c hac,pairOf b d hbd,pairOf a b hab,pairOf c d hcd) ∈ C ∨
    (pairOf a d had,pairOf b c hbc,pairOf a b hab,pairOf c d hcd) ∈ C

def palmFan (X : Type*) [Fintype X] [DecidableEq X] : Fan (LeafPair X) :=
  univ.filter quartetCover

def unit (d : E → ℝ) : Prop := lo d = 0 ∧ hi d = 1

def coarser (d u : E → ℝ) : Prop := ∀ q, 0 ≤ gap q d → 0 ≤ gap q u

def elementary (d : E → ℝ) : Prop := unit d ∧ ∀ u, unit u → coarser d u → u = d

def tests (G : Fan E) (z : E → ℝ) : Set (E → ℝ) :=
  {d | elementary d ∧ incident G z d}

def direction (y d : E → ℝ) : ℝ :=
  (⨆ e : ↥(MinimumSet y), d e.val) - (⨅ e : ↥(MaximumSet y), d e.val)

def score (z d y : E → ℝ) : ℝ := Radius (y-z) * direction (y-z) d

def fanUnique (G : Fan E) (law : Measure (E → ℝ)) (z : E → ℝ) : Prop :=
  ∀ u, onFan G u → 0 < Radius (u-z) → PopulationLoss law z < PopulationLoss law u

def empiricalUnique (G : Fan E) (x : ℕ → E → ℝ) (m : ℕ) (z : E → ℝ) : Prop :=
  ∀ u, onFan G u → 0 < Radius (u-z) →
    SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) z <
      SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) u

def signCondition (G : Fan E) (law : Measure (E → ℝ)) (z : E → ℝ) : Prop :=
  ∀ d ∈ tests G z, 0 < (∫ y, score z d y ∂law) ∨ ∀ᵐ y ∂law, score z d y = 0

def allSharp (G : Fan E) (law : Measure (E → ℝ)) (z : E → ℝ) : Prop :=
  ∀ d ∈ tests G z, 0 < ∫ y, score z d y ∂law

def lossDelta (z u y : E → ℝ) : ℝ := Radius (u-y) ^ 2 - Radius (z-y) ^ 2

def coneOptimal (C : Finset (Facet E)) (weight : I → ℝ) (data : I → E → ℝ)
    (z : E → ℝ) : Prop := ∀ u, fits C u → SampleLoss weight data z ≤ SampleLoss weight data u

def finiteScore (weight : I → ℝ) (data : I → E → ℝ) (z d : E → ℝ) : ℝ :=
  ∑ i, weight i * score z d (data i)

def empiricalMean (G : Fan E) (x : ℕ → E → ℝ) (m : ℕ) (z : E → ℝ) : Prop :=
  ∀ u, onFan G u →
    SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) z ≤
      SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) u

def fanPersistent (G : Fan E) (law : Measure (E → ℝ)) (z : E → ℝ) : Prop :=
  ∀ u, onFan G u → PopulationLoss law z < PopulationLoss law u ∨
    ((∀ᵐ y ∂law, lossDelta z u y = 0) ∧ signCondition G law u)
end

/- Stability and witnesses -/
section
variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

def fanGrowth (G : Fan E) (law : Measure (E → ℝ)) (z : E → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v, onFan G v →
    c * Radius (v-z) ≤ PopulationLoss law v - PopulationLoss law z

def fanPerturb (G : Fan E) (law : Measure (E → ℝ)) (z : E → ℝ) : Prop :=
  ∀ y, onFan G y → ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 ≤ t → t < ε →
    ∀ v, onFan G v → 0 < Radius (v-z) →
    0 < PopulationLoss law v - PopulationLoss law z + t * lossDelta z v y

def coneWitness (G : Fan E) (law : Measure (E → ℝ)) (z : E → ℝ) : Prop :=
  ∀ C ∈ G, (∀ v, fits C v → PopulationLoss law z < PopulationLoss law v) ∨
    ∃ u, fits C u ∧ (∀ᵐ y ∂law, lossDelta z u y = 0) ∧
      ∀ d, elementary d → tangent C u d →
        0 < (∫ y, score u d y ∂law) ∨ ∀ᵐ y ∂law, score u d y = 0
end

/- Finite contact systems -/
section
variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

abbrev Contact (I E : Type*) := Sum (Facet E) (I × E × E)

def restrictions (C : Finset (Facet E)) : Finset (Contact I E) :=
  C.disjSum univ

def motion (q : Contact I E) (d : E → ℝ) (p : I → ℝ) : ℝ :=
  match q with
  | .inl f => gap f d
  | .inr (i,e,f) => p i - (d e-d f)

def slack (data : I → E → ℝ) (q : Contact I E) (z : E → ℝ) (r : I → ℝ) : ℝ :=
  match q with
  | .inl f => gap f z
  | .inr (i,e,f) => r i - ((z e-data i e)-(z f-data i f))

def faceSystem (a : E) (weight : I → ℝ) (data : I → E → ℝ)
    (J : Finset (Contact I E)) (z : E → ℝ) (r : I → ℝ) : Prop :=
  z a = 0 ∧ (∀ q ∈ J, slack data q z r = 0) ∧
    ∀ (d : E → ℝ) (p : I → ℝ), d a = 0 → (∀ q ∈ J, motion q d p = 0) →
      ∑ i, weight i * r i * p i = 0

def basicPoint (C : Finset (Facet E)) (a : E) (weight : I → ℝ) (data : I → E → ℝ)
    (J : Finset (Contact I E)) (z : E → ℝ) : Prop :=
  J ⊆ restrictions C ∧ ∃ r, (∀ q ∈ restrictions C, 0 ≤ slack data q z r) ∧
    faceSystem a weight data J z r ∧ ∀ z' r', faceSystem a weight data J z' r' → z' = z ∧ r' = r

def candidates (C : Finset (Facet E)) (a : E) (weight : I → ℝ) (data : I → E → ℝ) :
    Set (E → ℝ) := {z | ∃ J, basicPoint C a weight data J z}
end

/- Sampling at a fixed radius -/
section
variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

def positivePart (z d y : E → ℝ) : ℝ := max 0 (direction (y-z) d)

def radial (z d : E → ℝ) (r b : ℝ) (y : E → ℝ) : ℝ :=
  2 * score z d y + r * (2 * b * positivePart z d y - b^2)

def scoreTest (law : Measure (E → ℝ)) (f : (E → ℝ) → ℝ) : Prop :=
  Measurable f ∧ MemLp f 2 law ∧ 0 < ∫ y, f y ∂law

def separates (G : Fan E) (z : E → ℝ) (r : ℝ) (H : Finset ((E → ℝ) → ℝ)) : Prop :=
  ∀ (x : ℕ → E → ℝ) (m : ℕ), (∀ f ∈ H, 0 < ∑ i ∈ range m, f (x i)) →
    ∀ v, onFan G v → 0 < Radius (v-z) → r ≤ Radius (v-z) →
      SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) z <
        SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val) v

def risk (law : Measure (E → ℝ)) (H : Finset ((E → ℝ) → ℝ)) : ℝ :=
  ∑ f ∈ H, variance f law / (∫ y, f y ∂law)^2

def failure (G : Fan E) (z : E → ℝ) (r : ℝ) (data : ℕ → Ω → E → ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ v, onFan G v ∧ 0 < Radius (v-z) ∧ r ≤ Radius (v-z) ∧
    SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => data i.val ω) v ≤
      SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => data i.val ω) z}
end

end StarStickinessDraft
end

@[expose] public section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

section
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
theorem completing_pairs_reduces_slope
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (w : Finset (LeafPair X)) :
    SampleSlope weight data (ConnectedCompletion w) ≤ SampleSlope weight data w := by sorry

theorem nonunique_star_iff_closed_partition
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (hnonstar : ∀ i, 0 < weight i → 0 < Radius (data i)) :
    (∃ u, Ultra u ∧ 0 < Radius u ∧ SampleLoss weight data u = SampleLoss weight data 0) ↔
      ∃ w, PartitionSet w ∧ w.Nonempty ∧ w ≠ univ ∧
        ImplicationsClosed weight data w := by sorry

theorem positive_star_atom_implies_uniqueness
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (ha : ∃ i, 0 < weight i ∧ Radius (data i) = 0) :
    ∀ u, Ultra u → 0 < Radius u → SampleLoss weight data 0 < SampleLoss weight data u := by sorry

theorem optimal_iff_active (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ ∀ w, active z w → 0 ≤ SampleSlope weight (centered data z) w := by sorry

theorem optimal_iff_ambient (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ ∀ u, SampleLoss weight data z ≤ SampleLoss weight data u := by sorry

theorem optimal_iff_allocation (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    optimal weight data z ↔ PositiveAllocation weight (centered data z) := by sorry

theorem candidate_atom_gap (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (i : I) (ha : Radius (centered data z i) = 0) (u : LeafPair X → ℝ) :
    SampleLoss weight data z + weight i * Radius (u-z) ^ 2 ≤ SampleLoss weight data u := by sorry

theorem nonunique_candidate (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (h : optimal weight data z)
    (hnon : ∀ i, 0 < weight i → 0 < Radius (centered data z i)) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
      ∃ w, active z w ∧ w.Nonempty ∧ w ≠ univ ∧ ImplicationsClosed weight (centered data z) w := by sorry

end
section
variable {I E X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
theorem rooted_star_cut_criterion
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      ∀ w, PartitionSet w → 0 ≤ SampleSlope weight data w := by sorry

theorem optimal_star_iff_balanced_allocation
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      PositiveAllocation weight data := by sorry

theorem sample_modulus (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    {z : LeafPair X → ℝ} (hz : Ultra z) (d : ℝ) :
    (∀ u, Ultra u → SampleLoss weight data z + 2 * d * Radius (u-z) ≤ SampleLoss weight data u) ↔
    ∀ w, active z w → w.Nonempty → w ≠ univ → d ≤ SampleSlope weight (centered data z) w := by sorry

theorem strict_test (weight : I → ℝ) (data a b : I → LeafPair X → ℝ)
    (h : Balanced weight data a b) (z : LeafPair X → ℝ) :
    (∀ w, active z w → w.Nonempty → w ≠ univ → 0 < SampleSlope weight data w) ↔
      ∀ e, hull z (tightArcs data a b) {e} = univ := by sorry

theorem persistent_test (weight : I → ℝ) (data a b : I → LeafPair X → ℝ)
    (h : Balanced weight data a b) (z : LeafPair X → ℝ) :
    (∀ w, active z w → 0 < SampleSlope weight data w ∨
      ∀ i, weight i * Radius (data i) * RayDifference (data i) w = 0) ↔
      ∀ i, 0 < weight i * Radius (data i) →
        (MaximumSet (data i) ∩ hull z (tightArcs data a b) (MinimumSet (data i))).Nonempty := by sorry

end
section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem exchangeable_ambient_star_margin
    (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (hR : 0 < ∫ y, Radius y ∂law) (u : LeafPair X → ℝ) :
    PopulationLoss law 0 +
        (∫ y, Radius y ∂law) * Radius u / ((Fintype.card X).choose 2 : ℝ) ≤
      PopulationLoss law u := by sorry

theorem exchangeable_cut (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (w : Finset (LeafPair X)) (he : w.Nonempty) (hf : w ≠ univ) :
    (∫ y, Radius y ∂law) / ((Fintype.card X).choose 2 : ℝ) ≤ expectedSlope law w := by sorry

theorem exchangeable_sharp_margin (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : LeafPair X → ℝ) :
    PopulationLoss law 0 + 2 * (∫ y, Radius y ∂law) * Radius u /
      ((Fintype.card X).choose 2 : ℝ) ≤ PopulationLoss law u := by sorry

theorem population_unique (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : LeafPair X → ℝ)
    (hr : 0 < Radius u) : PopulationLoss law 0 < PopulationLoss law u := by sorry

theorem exchangeable_partition (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (w : Finset (LeafPair X)) (hp : PartitionSet w) (he : w.Nonempty) (hf : w ≠ univ) :
    (∫ y, Radius y ∂law) / (Fintype.card X : ℝ) ≤ expectedSlope law w := by sorry

theorem exchangeable_rooted_margin (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {u : LeafPair X → ℝ} (hU : Ultra u) :
    PopulationLoss law 0 + 2 * ((∫ y, Radius y ∂law) / (Fintype.card X : ℝ)) * Radius u ≤
      PopulationLoss law u := by sorry

theorem ae_rooted_empirical {Ω : Type*} [MeasurableSpace Ω]
    (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ)
    (d : ℝ) (hd : d < (∫ y, Radius y ∂law) / (Fintype.card X : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ u, Ultra u →
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) 0 + 2 * d * Radius u ≤
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) u := by sorry

theorem extremal_orbit {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (y : LeafPair X → ℝ) (w v : Finset (LeafPair X)),
      Ultra y ∧ Radius y = 1 ∧ w.Nonempty ∧ w ≠ univ ∧ v.Nonempty ∧ v ≠ univ ∧ PartitionSet v ∧
      ((Fintype.card X).choose 2 : ℝ) * SampleSlope (fun _ => 1) (fun p => relabel p y) w =
        (Fintype.card (Equiv.Perm X) : ℝ) ∧
      (Fintype.card X : ℝ) * SampleSlope (fun _ => 1) (fun p => relabel p y) v =
        (Fintype.card (Equiv.Perm X) : ℝ) := by sorry

end
section
variable {I X : Type*} [Fintype X] [DecidableEq X]
theorem eventual_empirical_star
    (hn : 3 ≤ Fintype.card X) (data : ℕ → LeafPair X → ℝ)
    (hu : ∀ i, Ultra (data i)) (limit : Finset (LeafPair X) → ℝ)
    (hl : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ → 0 < limit w)
    (hc : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ →
      Filter.Tendsto
        (fun m : ℕ => SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) w)
        Filter.atTop (nhds (limit w))) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ u, Ultra u → 0 < Radius u →
        SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) 0 <
        SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) u := by sorry

end
section
variable {I E X : Type*} [Fintype I] [Fintype X] [DecidableEq X] [Nonempty I]
theorem sample_exists (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    ∃ z, Ultra z ∧ z ∈ Set.Icc 0 (fun _ => hi fun i => Radius (data i)) ∧
      ∀ u, SampleLoss weight data z ≤ SampleLoss weight data u := by sorry

theorem qp_certificate (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (hu : ∀ i, Ultra (data i)) (u : LeafPair X → ℝ) (r : I → ℝ)
    (hc : ∀ i e f, (u e - data i e) - (u f - data i f) ≤ r i)
    (hm : ∀ (v : LeafPair X → ℝ) (s : I → ℝ),
      (∀ i e f, (v e - data i e) - (v f - data i f) ≤ s i) →
        (∑ i, weight i * r i ^ 2) ≤ ∑ i, weight i * s i ^ 2) :
    Ultra (projection data u) ∧ optimal weight data (projection data u) := by sorry

end
section
variable {E : Type*} [DecidableEq E] [Fintype E] [Nonempty E]
theorem ray_distance (y : E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Radius (fun e => ray w t e - y e) =
      Radius y + t * RayDifference y w := by sorry

end
section
variable {E X I : Type*} [DecidableEq E] [Fintype I] [Fintype E] [Nonempty E]
theorem ray_loss (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (ray w t) =
      SampleLoss weight data 0 + t * (2 * SampleSlope weight data w +
        t * rayQuadratic weight data w) := by sorry

end
section
variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
theorem population_derivative (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (w : Finset E) :
    Tendsto (fun t : ℝ => (PopulationLoss law (ray w t) - PopulationLoss law 0) / t)
      (𝓝[>] 0) (𝓝 (2 * expectedSlope law w)) := by sorry

theorem law_cut_criterion (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    (∀ u, PopulationLoss law 0 ≤ PopulationLoss law u) ↔
    ∀ w, 0 ≤ expectedSlope law w := by sorry

end
section
variable {I E : Type*} [Fintype I] [Fintype E] [Nonempty E] [DecidableEq E]
theorem ambient_star_cut_criterion (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    (∀ u, SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
    ∀ w, 0 ≤ SampleSlope weight data w := by sorry

end
section
variable {I E X : Type*} [DecidableEq X]
theorem active_iff_ray [Fintype X] {z : LeafPair X → ℝ} (hz : Ultra z) (w : Finset (LeafPair X)) :
    active z w ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, Ultra (z + ray w t) := by sorry

end
section
variable {I E X : Type*} [Fintype X] [DecidableEq X]
theorem active_zero (w : Finset (LeafPair X)) : active 0 w ↔ PartitionSet w := by sorry

theorem law_modulus (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) (d : ℝ) :
    (∀ u, Ultra u → PopulationLoss law z + 2 * d * Radius (u-z) ≤ PopulationLoss law u) ↔
    ∀ w, active z w → w.Nonempty → w ≠ univ →
      d ≤ expectedSlope (law.map fun y => y-z) w := by sorry

end
section
variable {E X : Type*} [Fintype X] [DecidableEq X]
theorem population_criterion (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) :
    lawOptimal law z ↔ ∀ w, active z w → 0 ≤ expectedSlope (law.map fun y => y-z) w := by sorry

theorem population_ambient (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z) :
    lawOptimal law z ↔ ∀ u, PopulationLoss law z ≤ PopulationLoss law u := by sorry

theorem population_nonunique (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z)
    (h : lawOptimal law z) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ w, active z w ∧ w.Nonempty ∧ w ≠ univ ∧
        closedUnder (lawArcs (law.map fun y => y-z)) w := by sorry

theorem population_test (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z)
    (h : lawOptimal law z) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ e, hull z (lawArcs (law.map fun y => y-z)) {e} ≠ univ := by sorry

end
section
variable {I X : Type*} [Fintype X] [DecidableEq X] (z : LeafPair X → ℝ)
theorem competitor_test [Fintype I] (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hz : Ultra z) (h : optimal weight data z)
    (hnon : ∀ i, 0 < weight i → 0 < Radius (centered data z i)) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
      ∃ e, hull z (sampleArcs weight (centered data z)) {e} ≠ univ := by sorry

end
section
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
theorem tight_cut {weight : I → ℝ} {data a b : I → E → ℝ} (h : Balanced weight data a b)
    (w : Finset E) :
    0 ≤ SampleSlope weight data w ∧
      (SampleSlope weight data w = 0 ↔ closedUnder (tightArcs data a b) w) := by sorry

end
section
variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem iid_eventual (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y) (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {z : LeafPair X → ℝ} (hz : Ultra z) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empirical (fun i => data i ω) m z) ↔ persistent law z := by sorry

theorem iid_unique (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y) (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {z : LeafPair X → ℝ} (hz : Ultra z) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, identified (fun i => data i ω) m z) ↔
      persistent law z ∧ (sharp law z ∨ 0 < law (atomSet z)) := by sorry

end
section
variable {Ω E X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
theorem ae_exchangeable_empirical (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ)
    (d : ℝ) (hd : d < (∫ y, Radius y ∂law) / ((Fintype.card X).choose 2 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ u,
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) 0 + 2 * d * Radius u ≤
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) u := by sorry

end
section
variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem palm_membership (u : LeafPair X → ℝ) : onFan (palmFan X) u ↔ fourPoint u := by sorry

theorem finite_tests (weight : I → ℝ) (data : I → E → ℝ) {C : Finset (Facet E)}
    {z d : E → ℝ} (hd : tangent C z d) (hu : unit d) :
    ∃ u, elementary u ∧ tangent C z u ∧ finiteScore weight data z u ≤ finiteScore weight data z d := by sorry

theorem along_distance (z : E → ℝ) {d : E → ℝ} (hu : unit d) (y : E → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Radius (along z d t-y) = Radius (y-z) + t * direction (y-z) d := by sorry

theorem along_loss (weight : I → ℝ) (data : I → E → ℝ) (z : E → ℝ) {d : E → ℝ}
    (hu : unit d) : ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (along z d t) =
      SampleLoss weight data z + t * (2 * finiteScore weight data z d +
        t * ∑ i, weight i * direction (data i - z) d ^ 2) := by sorry

theorem cone_criterion (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    coneOptimal C weight data z ↔ ∀ d, elementary d → tangent C z d →
      0 ≤ finiteScore weight data z d := by sorry

theorem cone_tie (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 < weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) (h : coneOptimal C weight data z) :
    (∃ u, fits C u ∧ 0 < Radius (u-z) ∧ SampleLoss weight data u = SampleLoss weight data z) ↔
    (∀ i, data i ∉ atomSet z) ∧ ∃ d, elementary d ∧ tangent C z d ∧ ∀ i, score z d (data i) = 0 := by sorry

theorem cone_qp (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {C : Finset (Facet E)} {z : E → ℝ} :
    coneOptimal C weight data z ↔ ∀ (u : E → ℝ) (r : I → ℝ), fits C u →
      (∀ i e f, (u e-data i e) - (u f-data i f) ≤ r i) →
        SampleLoss weight data z ≤ ∑ i, weight i * r i ^ 2 := by sorry

theorem cone_sample_exists (C : Finset (Facet E)) (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    ∃ z, fits C z ∧ coneOptimal C weight data z := by sorry

theorem fan_sample_exists {G : Fan E} (hG : G.Nonempty) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ z, onFan G z ∧ ∀ u, onFan G u → SampleLoss weight data z ≤ SampleLoss weight data u := by sorry

theorem candidate_exists [Nonempty I] (C : Finset (Facet E)) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) :
    ∃ z ∈ candidates C a weight data, fits C z ∧ coneOptimal C weight data z := by sorry

theorem finite_fan [Nonempty I] (G : Fan E) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) (v : E → ℝ) :
    (∀ u, onFan G u → SampleLoss weight data v ≤ SampleLoss weight data u) ↔
      ∀ C ∈ G, ∀ u ∈ candidates C a weight data,
        SampleLoss weight data v ≤ SampleLoss weight data u := by sorry

theorem fan_polyhedra [Nonempty I] (G : Fan E) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) (u : E → ℝ) :
    (onFan G u ∧ ∀ v, onFan G v → SampleLoss weight data u ≤ SampleLoss weight data v) ↔
      ∃ C ∈ G, fits C u ∧ ∃ z ∈ candidates C a weight data,
        (∀ D ∈ G, ∀ v ∈ candidates D a weight data,
          SampleLoss weight data z ≤ SampleLoss weight data v) ∧
        ∀ i e f, (u e-data i e)-(u f-data i f) ≤ Radius (z-data i) := by sorry

theorem fan_derivative (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : E → ℝ) {d : E → ℝ} (hd : unit d) :
    Tendsto (fun t : ℝ => (PopulationLoss law (along z d t) - PopulationLoss law z) / t)
      (𝓝[>] 0) (𝓝 (2 * ∫ y, score z d y ∂law)) := by sorry

theorem cone_law_exists (C : Finset (Facet E)) (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    ∃ z, fits C z ∧ ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u := by sorry

theorem fan_law_exists {G : Fan E} (hG : G.Nonempty) (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) :
    ∃ z, onFan G z ∧ ∀ u, onFan G u → PopulationLoss law z ≤ PopulationLoss law u := by sorry

theorem cone_margin (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (b : ℝ)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    (∀ u, fits C u → 2 * b * Radius (u-z) ≤ PopulationLoss law u - PopulationLoss law z) ↔
    ∀ d, elementary d → tangent C z d → b ≤ ∫ y, score z d y ∂law := by sorry

theorem cone_law_criterion (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) :
    (∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u) ↔
    ∀ d, elementary d → tangent C z d → 0 ≤ ∫ y, score z d y ∂law := by sorry

theorem cone_law_tie (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z)
    (h : ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u) :
    (∃ u, fits C u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ d, elementary d ∧ tangent C z d ∧
        ∀ e f, lawArcs (law.map fun y => y-z) e f → d f ≤ d e := by sorry

theorem iid_fan_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) ↔
      fanPersistent G law z := by sorry

theorem iid_fan_unique (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) ↔
      fanUnique G law z ∧ signCondition G law z ∧ (allSharp G law z ∨ 0 < law (atomSet z)) := by sorry

theorem perturb_criterion (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hz : onFan G z) :
    (fanPerturb G law z ↔ fanUnique G law z ∧ allSharp G law z) ∧
    (fanGrowth G law z ↔ fanUnique G law z ∧ allSharp G law z) := by sorry

theorem iid_witness (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalMean G (fun i => data i ω) m z) ↔
      coneWitness G law z := by sorry

theorem iid_pull_criterion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ} (hz : onFan G z)
    (hp : ∀ d ∈ tests G z, ¬ ∀ᵐ y ∂law, score z d y = 0) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) ↔
      fanPerturb G law z := by sorry

theorem constant_replacement {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ}
    {b : ℝ} (hb : 0 < b) :
    (∀ v, onFan G v → 2 * b * Radius (v-z) ≤ PopulationLoss law v - PopulationLoss law z) ↔
    ∀ (ν ξ : Measure (E → ℝ)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ],
      Integrable (fun y => Radius y ^ 2) ν → Integrable (fun y => Radius y ^ 2) ξ →
      ∀ t : ℝ, 0 ≤ t →
        t * ((∫ y, Radius (z-y) ∂ν) + (∫ y, Radius (z-y) ∂ξ)) < b →
        ∀ v, onFan G v → 0 < Radius (v-z) →
          0 < PopulationLoss law v - PopulationLoss law z +
            t * ((PopulationLoss ν v - PopulationLoss ν z) -
              (PopulationLoss ξ v - PopulationLoss ξ z)) := by sorry

theorem contamination (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hz : onFan G z) :
    fanPerturb G law z ↔ ∃ b : ℝ, 0 < b ∧
      ∀ (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν],
        Integrable (fun y => Radius y ^ 2) ν →
        ∀ t : ℝ, 0 ≤ t → t * (∫ y, Radius (z-y) ∂ν) < b →
          ∀ v, onFan G v → 0 < Radius (v-z) →
            0 < PopulationLoss law v - PopulationLoss law z +
              t * (PopulationLoss ν v - PopulationLoss ν z) := by sorry

theorem tangent_strict (weight : I → ℝ) (data : I → E → ℝ) (C : Finset (Facet E))
    (z : E → ℝ) :
    (∀ d, elementary d → tangent C z d → 0 < finiteScore weight data z d) ↔
      ∀ d, 0 < Radius d → tangent C z d → 0 < finiteScore weight data z d := by sorry

theorem tangent_sign (weight : I → ℝ) (data : I → E → ℝ) (C : Finset (Facet E))
    (z : E → ℝ) :
    (∀ d, elementary d → tangent C z d →
      0 < finiteScore weight data z d ∨ ∀ i, score z d (data i) = 0) ↔
    (∀ d, 0 < Radius d → tangent C z d →
      0 < finiteScore weight data z d ∨ ∀ i, score z d (data i) = 0) := by sorry

theorem variance_bound (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (hz : fits C z) (h : ∀ u, fits C u → PopulationLoss law z ≤ PopulationLoss law u)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ d, elementary d → tangent C z d → b ≤ ∫ y, positivePart z d y ∂law)
    {v : E → ℝ} (hv : fits C v) :
    b^2 * Radius (v-z)^2 ≤ PopulationLoss law v - PopulationLoss law z := by sorry

theorem finite_variance (weight : I → ℝ) (data : I → E → ℝ) (hw : ∀ i, 0 < weight i)
    {C : Finset (Facet E)} {z : E → ℝ} (hz : fits C z) (h : coneOptimal C weight data z) :
    (¬ ∃ v, fits C v ∧ 0 < Radius (v-z) ∧ SampleLoss weight data v = SampleLoss weight data z) ↔
      (∀ d, elementary d → tangent C z d → 0 < ∑ i, weight i * positivePart z d (data i)) := by sorry

theorem variance_global (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {G : Fan E} {z : E → ℝ}
    (hu : fanUnique G law z)
    (hp : ∀ d ∈ tests G z, 0 < ∫ y, positivePart z d y ∂law) :
    ∃ k : ℝ, 0 < k ∧ ∀ v, onFan G v →
      k * Radius (v-z)^2 ≤ PopulationLoss law v - PopulationLoss law z := by sorry

theorem exclusion_tests (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {C : Finset (Facet E)} {z : E → ℝ}
    (h : ∀ u, fits C u → PopulationLoss law z < PopulationLoss law u) :
    ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates {C} z 0 H := by sorry

theorem sampling_tests (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {G : Fan E} {z : E → ℝ}
    (hu : fanUnique G law z) {r : ℝ} (hr : 0 ≤ r)
    (hh : allSharp G law z ∨
      (0 < r ∧ ∀ d ∈ tests G z, 0 < ∫ y, positivePart z d y ∂law)) :
    ∃ H, (∀ f ∈ H, scoreTest law f) ∧ separates G z r H := by sorry

theorem positive_perturbations {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ} :
    fanPerturb G law z ↔ ∀ y, onFan G y → ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      ∀ v, onFan G v → 0 < Radius (v-z) →
      0 < PopulationLoss law v - PopulationLoss law z + t * lossDelta z v y := by sorry

theorem palm_translation (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : LeafPair X → ℝ) (hz : fourPoint z)
    (hm : ∀ v, fourPoint v → PopulationLoss law z ≤ PopulationLoss law v)
    (s : ℝ) (hs : 0 < s) :
    ∃ c : LeafPair X → ℝ, Measurable (fun y => y-c) ∧
      (∀ y, Radius (y-(y-c)) = s ∧ (fourPoint (y-c) ↔ fourPoint y)) ∧
      IsProbabilityMeasure (law.map fun y => y-c) ∧
      Integrable (fun y => Radius y ^ 2) (law.map fun y => y-c) ∧ fourPoint (z-c) ∧
      ∀ v, fourPoint v → PopulationLoss (law.map fun y => y-c) (z-c) ≤
        PopulationLoss (law.map fun y => y-c) v := by sorry

theorem palm_breakdown (hn : 3 ≤ Fintype.card X) (law : Measure (LeafPair X → ℝ))
    (z : LeafPair X → ℝ) (hz : fourPoint z) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t) :
    ∃ y v, fourPoint y ∧ fourPoint v ∧ ∀ u, Radius (u-z) ≤ r →
      PopulationLoss law v + t * Radius (v-y)^2 < PopulationLoss law u + t * Radius (u-y)^2 := by sorry

end
section
variable {E I X Ω : Type*} [Fintype E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem tests_finite (G : Fan E) (z : E → ℝ) : (tests G z).Finite := by sorry

theorem candidates_finite (C : Finset (Facet E)) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) : (candidates C a weight data).Finite := by sorry

end
section
variable {E I X Ω : Type*} [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
theorem sampling_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : Pairwise fun i j => IndepFun (data i) (data j) μ)
    {G : Fan E} {z : E → ℝ} {r : ℝ} {H : Finset ((E → ℝ) → ℝ)}
    (hh : ∀ f ∈ H, scoreTest law f) (hs : separates G z r H) {m : ℕ} (hpos : 0 < m) :
    μ (failure G z r data m) ≤ ENNReal.ofReal (risk law H / m) := by sorry

end

end StarStickinessDraft
