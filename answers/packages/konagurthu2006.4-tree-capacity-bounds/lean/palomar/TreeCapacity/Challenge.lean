import Mathlib

set_option autoImplicit false

namespace TreeCapacityChallenge

open scoped BigOperators

def Loads {R E : Type*} [Fintype R] [DecidableEq E]
    (support : R → Finset E) (weight : R → ℝ) (e : E) : ℝ :=
  ∑ r, if e ∈ support r then weight r else 0

def CapacityFeasible {R E : Type*} [Fintype R] [DecidableEq E]
    (support : R → Finset E) (weight : R → ℝ) : Prop :=
  (∀ r, 0 ≤ weight r) ∧ ∀ e, Loads support weight e ≤ 1

def Preserves {A V : Type*}
    (project : A → ℕ → Set V) (admitted : ℕ → Set V)
    (score : A → ℝ) (U : ℝ) (level : ℕ) : Prop :=
  ∀ alignment, score alignment ≤ U → project alignment level ⊆ admitted level

abbrev Rows (n : ℕ) := Finset (Fin n)

def subjectPairs (n : ℕ) : Finset (Rows n) := Finset.powersetCard 2 Finset.univ

def starPairCost (S : Rows 4) : ℝ := if 0 ∈ S then 2 else 1
def starTripleCost (S : Rows 4) : ℝ := if 0 ∈ S then 3 else 2

def binaryStarCost (minority : Rows 4) : ℝ :=
  (min minority.card (4 - minority.card) : ℕ)

noncomputable def mismatchCut (weight : Rows 4 → ℝ) (minority : Rows 4) : ℝ :=
  (subjectPairs 4).sum fun pair =>
    if (pair ∩ minority).card = 1 then weight pair else 0


open scoped BigOperators

noncomputable section

theorem resourcePackingBound {R E : Type*} [Fintype R] [Fintype E] [DecidableEq E]
    (support : R → Finset E) (weight subcost : R → ℝ) (charge : E → ℝ)
    (hPack : CapacityFeasible support weight) (hCharge : ∀ e, 0 ≤ charge e)
    (hSub : ∀ r, subcost r ≤ (support r).sum charge) :
    (∑ r, weight r * subcost r) ≤ ∑ e, charge e := by
  sorry

theorem overloadedConcentratedResource {R E : Type*} [Fintype R] [DecidableEq E]
    (support : R → Finset E) (weight : R → ℝ) (e : E)
    (hOver : 1 < Loads support weight e) :
    (1 : ℝ) < ∑ r, weight r * (if e ∈ support r then 1 else 0) := by
  sorry

theorem overlapConditioning {Y Z : Type*} (π : Y → Z) (through : Y → ℝ)
    (x : Z) (value : ℝ) (y : Y)
    (hAgree : π y = x)
    (hMin : IsLeast (through '' {z : Y | π z = x}) value) : value ≤ through y := by
  sorry

theorem packedCandidateWithinBudget {R E : Type*} [Fintype R] [Fintype E] [DecidableEq E]
    (support : R → Finset E) (weight conditional projected : R → ℝ)
    (charge : E → ℝ) (U : ℝ)
    (hPack : CapacityFeasible support weight) (hCharge : ∀ e, 0 ≤ charge e)
    (hProjection : ∀ r, projected r ≤ (support r).sum charge)
    (hConditional : ∀ r, conditional r ≤ projected r)
    (hBudget : (∑ e, charge e) ≤ U) :
    (∑ r, weight r * conditional r) ≤ U := by
  sorry

theorem stagePreservation {A V : Type*}
    (project : A → ℕ → Set V) (admitted : ℕ → Set V) (cost : A → ℝ) (U : ℝ)
    (hStep : ∀ level, (∀ m < level, Preserves project admitted cost U m) →
       Preserves project admitted cost U level) :
    ∀ level, Preserves project admitted cost U level := by
  sorry

theorem exactBudgetRestriction {A : Type*}
    (cost : A → ℝ) (retained : Set A) (incumbent opt restricted : A)
    (hGlobal : ∀ a, cost opt ≤ cost a)
    (hCoverage : ∀ a, cost a ≤ cost incumbent → a ∈ retained)
    (hRestricted : ∀ a ∈ retained, cost restricted ≤ cost a) :
    cost restricted = cost opt := by
  sorry

theorem starAnyPairPacking (weight : Rows 4 → ℝ)
    (hWeight : ∀ S ∈ subjectPairs 4, 0 ≤ weight S)
    (hCap : ∀ i : Fin 4,
       (subjectPairs 4).sum (fun S => if i ∈ S then weight S else 0) ≤ 1) :
    (subjectPairs 4).sum (fun S => weight S * starPairCost S) ≤ 3 := by
  sorry

theorem starUniformTriples :
    (∀ i : Fin 4, (Finset.powersetCard 3 (Finset.univ : Rows 4)).sum
      (fun S => if i ∈ S then (1 / 3 : ℝ) else 0) ≤ 1) ∧
    (Finset.powersetCard 3 (Finset.univ : Rows 4)).sum
      (fun S => (1 / 3 : ℝ) * starTripleCost S) = 11 / 3 := by
  sorry

theorem binaryStarHasNoFixedPairWeights :
    ¬ ∃ weight : Rows 4 → ℝ, ∀ minority, mismatchCut weight minority = binaryStarCost minority := by
  sorry

theorem weightedProjectionMultiplicity {n k : ℕ} (cost : Rows n → ℝ)
    (hk : 2 ≤ k) (hn : k ≤ n) :
    (Finset.powersetCard k (Finset.univ : Rows n)).sum
      (fun S => (subjectPairs n).sum (fun pair => if pair ⊆ S then cost pair else 0)) =
    (Nat.choose (n - 2) (k - 2) : ℝ) * (subjectPairs n).sum cost := by
  sorry

theorem linearEmissionShift {X : Type*} [Fintype X]
    (cost first second : X → ℝ) (amount n m : ℝ)
    (hFirst : (∑ x, first x) = n) (hSecond : (∑ x, second x) = m) :
    (∑ x, cost x + amount * (first x + second x)) =
      (∑ x, cost x) + amount * (n + m) := by
  sorry

end

end TreeCapacityChallenge
