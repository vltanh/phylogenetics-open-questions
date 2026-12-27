module
public import Mathlib

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter
namespace DiscoCount

noncomputable section

/-- The finite rooted-tree data used by the count moment argument. -/
structure Ancestry (V L : Type*) where
  root : V
  tip : L → V
  lca : L → L → V
  edge : V → V → Prop
  internalEdge : V → V → Prop

structure CountProcess (Ω V L : Type*) [MeasurableSpace Ω] where
  tree : Ancestry V L
  law : Measure Ω
  count : V → Ω → ℕ
  A : V → Ω → ℝ
  commonA : Ω → ℝ
  tipScale : L → ℝ
  observationScale : L → ℝ
  observed : L → Ω → ℕ
  information : V → MeasurableSpace Ω
  observationInformation : MeasurableSpace Ω

variable {Ω V L : Type*} [MeasurableSpace Ω]

noncomputable def scaled (P : CountProcess Ω V L) (v : V) (ω : Ω) : ℝ :=
  P.commonA ω * P.count v ω / P.A v ω

def observedReal (P : CountProcess Ω V L) (i : L) (ω : Ω) : ℝ :=
  P.observed i ω

def nonemptyObservation (P : CountProcess Ω V L) : Set Ω :=
  {ω | ∃ i, 0 < P.observed i ω}

noncomputable def survival (P : CountProcess Ω V L) : ℝ :=
  (P.law (nonemptyObservation P)).toReal

noncomputable def observedMean (P : CountProcess Ω V L) (f : Ω → ℝ) : ℝ :=
  (∫ ω in nonemptyObservation P, f ω ∂P.law) / survival P

noncomputable def similarity (P : CountProcess Ω V L) (i j : L) : ℝ :=
  observedMean P (fun ω => observedReal P i ω * observedReal P j ω) /
    (observedMean P (observedReal P i) * observedMean P (observedReal P j))

/-- Conditional mean and split product laws of the scaled branching process.
The product law is the second-moment consequence of conditional independence.
The observation fields are the analogous consequences for tip detection. -/
structure BranchingLaws (P : CountProcess Ω V L) : Prop where
  probability : IsProbabilityMeasure P.law
  measurableObservation : MeasurableSet (nonemptyObservation P)
  information_le : ∀ v, P.information v ≤ ‹MeasurableSpace Ω›
  observationInformation_le : P.observationInformation ≤ ‹MeasurableSpace Ω›
  measurableScaled : ∀ v, StronglyMeasurable[P.information v] (scaled P v)
  positiveA : ∀ v ω, 0 < P.A v ω
  positiveCommon : ∀ ω, 0 < P.commonA ω
  positiveTipScale : ∀ i, 0 < P.tipScale i
  positiveObservationScale : ∀ i, 0 < P.observationScale i
  balancedTips : ∀ i ω, P.A (P.tree.tip i) ω = P.tipScale i * P.commonA ω
  integrableScaled : ∀ v, Integrable (scaled P v) P.law
  squaredScaled : ∀ v, Integrable (fun ω => scaled P v ω ^ 2) P.law
  positiveMean : 0 < ∫ ω, scaled P P.tree.root ω ∂P.law
  rootMean : ∀ v, MeasureTheory.condExp (P.information P.tree.root) P.law (scaled P v)
    =ᵐ[P.law] scaled P P.tree.root
  conditionalMean : ∀ v w, P.tree.edge v w →
    MeasureTheory.condExp (P.information v) P.law (scaled P w) =ᵐ[P.law] scaled P v
  splitProduct : ∀ i j, i ≠ j →
    MeasureTheory.condExp (P.information (P.tree.lca i j)) P.law
      (fun ω => scaled P (P.tree.tip i) ω * scaled P (P.tree.tip j) ω)
      =ᵐ[P.law] (fun ω => scaled P (P.tree.lca i j) ω ^ 2)
  positiveEdgeVariance : ∀ v w, P.tree.internalEdge v w →
    0 < ∫ ω, (scaled P w ω - scaled P v ω) ^ 2 ∂P.law
  internalIsEdge : ∀ v w, P.tree.internalEdge v w → P.tree.edge v w
  integrableObserved : ∀ i, Integrable (observedReal P i) P.law
  squaredObserved : ∀ i, Integrable (fun ω => observedReal P i ω ^ 2) P.law
  observedSingle : ∀ i,
    MeasureTheory.condExp P.observationInformation P.law (observedReal P i)
      =ᵐ[P.law] (fun ω => P.observationScale i * (P.count (P.tree.tip i) ω : ℝ))
  observedPair : ∀ i j, i ≠ j →
    MeasureTheory.condExp P.observationInformation P.law
      (fun ω => observedReal P i ω * observedReal P j ω)
      =ᵐ[P.law] (fun ω => P.observationScale i * P.observationScale j *
        (P.count (P.tree.tip i) ω : ℝ) * (P.count (P.tree.tip j) ω : ℝ))

noncomputable def nodeSimilarity (P : CountProcess Ω V L) (v : V) : ℝ :=
  survival P * (∫ ω, (scaled P v ω) ^ 2 ∂P.law) /
    (∫ ω, scaled P P.tree.root ω ∂P.law) ^ 2

/-- Giving internal vertices heights realizes a path metric from the LCA heights. -/
noncomputable def leafDistance (P : CountProcess Ω V L) [DecidableEq L]
    (K : ℝ) (i j : L) : ℝ :=
  if i = j then 0 else K - similarity P i j

/-- Expected pair distances under survival conditioning are assembled from the
off-path wing probabilities. The root-suppression cases enter via qv and qw. -/
structure InternalWingData where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  qv : ℝ
  qw : ℝ

def wingEdgeLength (x : InternalWingData) : ℝ :=
  (x.a + x.b - x.qv * (x.a + x.b - x.a * x.b) +
   x.c + x.d - x.qw * (x.c + x.d - x.c * x.d)) / 2

/-- Caterpillar with consecutive branch vertices and the given leaf attachment indices. -/
def caterpillarDistance {n : ℕ} (attach : Fin n → ℕ)
    (S : Finset (Fin n)) (i j : Fin n) : ℕ :=
  let lo := min (attach i) (attach j)
  let hi := max (attach i) (attach j)
  let rank := Finset.Icc lo hi
  1 + (rank.filter fun a =>
    ∃ z ∈ S, z ≠ i ∧ z ≠ j ∧ max lo (min hi (attach z)) = a).card

def maskMass {n : ℕ} (p : Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∏ i, if i ∈ S then p i else 1 - p i

def filteredDistance {n : ℕ} (attach : Fin n → ℕ) (p : Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  let masks := (Finset.univ : Finset (Fin n)).powerset.filter
    fun S => i ∈ S ∧ j ∈ S ∧ 4 ≤ S.card
  (∑ S ∈ masks, maskMass p S * caterpillarDistance attach S i j) /
    (∑ S ∈ masks, maskMass p S)

def attach5 : Fin 5 → ℕ := ![0, 0, 1, 2, 2]
def survive5 : Fin 5 → ℚ := ![1/2, 1/3, 1/2, 1/2, 1/3]

def attach6 : Fin 6 → ℕ := ![0, 0, 1, 2, 3, 3]
def swapped6 : Fin 6 → ℕ := ![0, 0, 1, 3, 3, 2]
def survive6 : Fin 6 → ℚ := ![1/100, 1, 1, 1/1000, 1/100, 1/50]

def bmeScore {n : ℕ} (attach : Fin n → ℕ) (D : Fin n → Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, if i < j then
    D i j / (2 : ℚ) ^ (caterpillarDistance attach Finset.univ i j - 1)
  else 0

end

end DiscoCount
