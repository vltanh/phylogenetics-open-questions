module

public import Mathlib

/-! Real confidence interval endpoints, pair ages and finite probability laws. -/

@[expose] public section

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace ClockRegions

structure MatchInterval where
  lower : ℝ
  upper : ℝ

def MatchInterval.Valid (I : MatchInterval) : Prop :=
  0 ≤ I.lower ∧ I.lower ≤ I.upper ∧ I.upper ≤ 1

def MatchInterval.Contains (I : MatchInterval) (probability : ℝ) : Prop :=
  I.lower ≤ probability ∧ probability ≤ I.upper

structure DistanceInterval where
  lower : ℝ
  upper : Option ℝ

def DistanceInterval.Valid (I : DistanceInterval) : Prop :=
  0 ≤ I.lower ∧ ∀ u : ℝ, I.upper = some u → I.lower ≤ u

def DistanceInterval.Contains (I : DistanceInterval) (distance : ℝ) : Prop :=
  I.lower ≤ distance ∧ ∀ u : ℝ, I.upper = some u → distance ≤ u

noncomputable def matchProbability (baseline distance : ℝ) : ℝ :=
  baseline + (1 - baseline) * Real.exp (-distance)

noncomputable def distanceAt (baseline probability : ℝ) : ℝ :=
  -Real.log ((probability - baseline) / (1 - baseline))

noncomputable def invert (b : ℝ) (I : MatchInterval) : Option DistanceInterval :=
  if I.upper ≤ b then none
  else some ⟨distanceAt b I.upper,
    if b < I.lower then some (distanceAt b I.lower) else none⟩

def optionalContains (I : Option DistanceInterval) (d : ℝ) : Prop :=
  ∃ bounds : DistanceInterval, I = some bounds ∧ bounds.Contains d

def linearBounds {P : Type*} (a : P → ℝ) (I : P → DistanceInterval) : Prop :=
  (∀ p : P, 0 < (I p).lower → 0 < a p) ∧
  (∀ q : P, (I q).upper = some 0 → a q = 0) ∧
  (∀ (p q : P) (u : ℝ), (I q).upper = some u → (I p).lower * a q ≤ u * a p)

def positiveRateExists {P : Type*} (a : P → ℝ) (I : P → DistanceInterval) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ p : P, (I p).Contains (r * a p)

structure TreeChart (V P : Type*) where
  root : V
  isTip : V → Prop
  isChildOf : V → V → Prop
  mrca : P → V

def TreeChart.WellAged {V P : Type*} (T : TreeChart V P) (h : V → ℝ) : Prop :=
  h T.root = 1 ∧
  (∀ v : V, 0 ≤ h v ∧ h v ≤ 1) ∧
  (∀ v : V, T.isTip v → h v = 0) ∧
  (∀ child parent : V, T.isChildOf child parent → h child ≤ h parent)

def TreeChart.pairAges {V P : Type*} (T : TreeChart V P) (h : V → ℝ) (p : P) : ℝ :=
  h (T.mrca p)

noncomputable def moleculeAccepted {P : Type*} (a : P → ℝ)
    (baseline : ℝ) (I : P → MatchInterval) : Prop :=
  ∃ bounds : P → DistanceInterval,
    (∀ p : P, invert baseline (I p) = some (bounds p)) ∧ linearBounds a bounds

noncomputable def JointRegion {L V P : Type*} (T : TreeChart V P) (h : V → ℝ)
    (b : L → ℝ) (I : L → P → MatchInterval) : Prop :=
  T.WellAged h ∧ ∀ j : L, moleculeAccepted (T.pairAges h) (b j) (I j)

noncomputable def eventMass {D : Type*} [Fintype D] (mass : D → ℝ)
    (event : D → Prop) : ℝ := by
  classical
  exact ∑ d ∈ Finset.univ.filter event, mass d

end ClockRegions
-- END SHARED DEFINITIONS
