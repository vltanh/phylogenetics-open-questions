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

-- BEGIN SHARED DEFINITIONS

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

-- END SHARED DEFINITIONS
