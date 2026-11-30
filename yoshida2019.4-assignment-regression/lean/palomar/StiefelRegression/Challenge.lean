import Mathlib

/-!
Assignment coordinates for finite Stiefel tropical regression.

All conventions are max-plus.  `CircuitCondition` is the maximal-minor
circuit condition expanded into assignments: on any r+1 columns, a maximum
assignment omitting one column has a tied maximum which uses that column.
No valuated-matroid or LP-duality assumption is built into this definition.
-/

namespace StiefelRegression

open Finset

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

abbrev Matching (R C : Type*) := R ↪ C

def weight (w : R → C → ℝ) (f : Matching R C) : ℝ :=
  ∑ i, w i (f i)

def Uses (f : Matching R C) (j : C) : Prop := ∃ i, f i = j

def Within (f g : Matching R C) (j : C) : Prop :=
  ∀ i, g i = j ∨ Uses f (g i)

def IsMaximum (w : R → C → ℝ) (f : Matching R C) : Prop :=
  ∀ g, weight w g ≤ weight w f

def LocalMaximum (w : R → C → ℝ) (f : Matching R C) (j : C) : Prop :=
  ∀ g, Within f g j → weight w g ≤ weight w f

def CircuitCondition (w : R → C → ℝ) : Prop :=
  ∀ f j, ¬ Uses f j → LocalMaximum w f j →
    ∃ g, Within f g j ∧ Uses g j ∧ weight w f ≤ weight w g

def LoopFree (w : R → C → ℝ) : Prop :=
  ∀ j, ∃ f, Uses f j ∧ IsMaximum w f

def shifted (A : R → C → ℝ) (y : C → ℝ) : R → C → ℝ :=
  fun i j => A i j - y j

def InStiefel (A : R → C → ℝ) (y : C → ℝ) : Prop :=
  CircuitCondition (shifted A y)

/-- A coordinate-only epigraph for the tropical distance. -/
def LossBound (x y : C → ℝ) (t : ℝ) : Prop :=
  ∀ j k, x j - y j - x k + y k ≤ t

noncomputable def tropicalDistance [Nonempty C] (x y : C → ℝ) : ℝ :=
  (Finset.univ : Finset (C × C)).sup' Finset.univ_nonempty
    (fun p => x p.1 - y p.1 - x p.2 + y p.2)

def DistanceRegression [Nonempty C] (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (A : R → C → ℝ) (y : I → C → ℝ),
    (∀ i, InStiefel A (y i)) ∧ (∑ i, tropicalDistance (x i) (y i)) ≤ q

def RegressionFeasible (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (A : R → C → ℝ) (y : I → C → ℝ) (t : I → ℝ),
    (∀ i, InStiefel A (y i)) ∧ (∀ i, LossBound (x i) (y i) (t i)) ∧
      (∑ i, t i) ≤ q

/-- Once the embeddings F are fixed, every displayed condition is linear. -/
def BranchFeasible (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (F : I → C → Matching R C) (A : R → C → ℝ)
      (y : I → C → ℝ) (t : I → ℝ),
    (∀ i j, Uses (F i j) j) ∧
    (∀ i j g, weight (shifted A (y i)) g ≤ weight (shifted A (y i)) (F i j)) ∧
    (∀ i, LossBound (x i) (y i) (t i)) ∧ (∑ i, t i) ≤ q

def DualValue (a : R → ℝ) (b : C → ℝ) : ℝ := (∑ i, a i) + ∑ j, b j

def DualFeasible (w : R → C → ℝ) (a : R → ℝ) (b : C → ℝ) : Prop :=
  (∀ j, 0 ≤ b j) ∧ ∀ i j, w i j ≤ a i + b j

/-- The standard finite rectangular-assignment strong-duality statement.
It is an explicit background hypothesis, not an axiom declaration. -/
def AssignmentDuality (w : R → C → ℝ) : Prop :=
  ∃ (a : R → ℝ) (b : C → ℝ) (f : Matching R C),
    DualFeasible w a b ∧ weight w f = DualValue a b

def DualCertificate (w : R → C → ℝ) : Prop :=
  ∃ (a : R → ℝ) (b : C → ℝ) (F : C → Matching R C),
    DualFeasible w a b ∧ (∀ j, Uses (F j) j) ∧
      ∀ j, weight w (F j) = DualValue a b

/-- Actual Boolean selectors: one selected column per row, at most one
selected row per column, and the distinguished target column is selected. -/
def Selector (z : R → C → Bool) (target : C) : Prop :=
  (∀ i, ∃! j, z i j = true) ∧
  (∀ j i k, z i j = true → z k j = true → i = k) ∧
    ∃ i, z i target = true

def IndicatorCertificate (w : R → C → ℝ) : Prop :=
  ∃ (a : R → ℝ) (b : C → ℝ) (z : C → R → C → Bool) (s : C → R → ℝ),
    DualFeasible w a b ∧ (∀ j, Selector (z j) j) ∧
      (∀ j i k, z j i k = true → s j i = w i k) ∧
        ∀ j, (∑ i, s j i) = DualValue a b

def IndicatorRegression (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (A : R → C → ℝ) (y : I → C → ℝ) (t : I → ℝ),
    (∀ i, IndicatorCertificate (shifted A (y i))) ∧
      (∀ i, LossBound (x i) (y i) (t i)) ∧ (∑ i, t i) ≤ q

end StiefelRegression

namespace StiefelRegressionChallenge
open StiefelRegression

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

/-- Lemma 1: concrete alternating reachable-row switch. Source-reviewed uncompiled draft. -/
theorem alternating_switch (w : R → C → ℝ) (f g : Matching R C)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  sorry

/-- Proposition 2: expanded Stiefel circuits iff covering maximum assignments. Source-reviewed uncompiled draft. -/
theorem circuit_iff_loopFree [Nonempty (Matching R C)] (w : R → C → ℝ) :
    CircuitCondition w ↔ LoopFree w := by
  sorry

/-- Section 2: assignment weight after subtracting fitted coordinates. Source-reviewed uncompiled draft. -/
theorem shifted_weight (A : R → C → ℝ) (y : C → ℝ) (f : Matching R C) :
    weight (shifted A y) f = weight A f - ∑ i, y (f i) := by
  sorry

/-- Equation (2): common offset for expanded maximal-minor terms. Source-reviewed uncompiled draft. -/
theorem circuit_term_shift (A : R → C → ℝ) (y : C → ℝ)
    (f : Matching R C) (j : C) (total : ℝ)
    (hs : (∑ i, y (f i)) + y j = total) :
    weight A f + y j = weight (shifted A y) f + total := by
  sorry

/-- Theorem 3: exact tropical-distance epigraph. Source-reviewed uncompiled draft. -/
theorem lossBound_iff_distance_le [Nonempty C] (x y : C → ℝ) (t : ℝ) :
    LossBound x y t ↔ tropicalDistance x y ≤ t := by
  sorry

/-- Theorem 3: total-distance sublevel equals epigraph sublevel. Source-reviewed uncompiled draft. -/
theorem regression_iff_distance [Nonempty C] (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := by
  sorry

/-- Theorem 3: exact finite matching-branch reduction. Source-reviewed uncompiled draft. -/
theorem regression_iff_branch [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := by
  sorry

/-- Section 4, eq:weak: rectangular assignment weak duality. Source-reviewed uncompiled draft. -/
theorem weak_duality (w : R → C → ℝ) (a : R → ℝ) (b : C → ℝ)
    (hd : DualFeasible w a b) (f : Matching R C) :
    weight w f ≤ DualValue a b := by
  sorry

/-- Theorem 4: certificate soundness, without strong-duality hypothesis. Source-reviewed uncompiled draft. -/
theorem dualCertificate_sound (w : R → C → ℝ)
    (hc : DualCertificate w) : LoopFree w := by
  sorry

/-- Theorem 4: shared-price certificates, assuming Background D explicitly. Source-reviewed uncompiled draft. -/
theorem dualCertificate_iff (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    DualCertificate w ↔ LoopFree w := by
  sorry

/-- Theorem 5: Boolean selector model iff embedding certificate. Source-reviewed uncompiled draft. -/
theorem indicator_iff_dualCertificate (w : R → C → ℝ) :
    IndicatorCertificate w ↔ DualCertificate w := by
  sorry

/-- Theorem 5: indicator model iff actual expanded Stiefel circuits, under D. Source-reviewed uncompiled draft. -/
theorem indicator_iff_circuit [Nonempty (Matching R C)]
    (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    IndicatorCertificate w ↔ CircuitCondition w := by
  sorry

/-- Theorem 5: exact full indicator regression formulation, under D. Source-reviewed uncompiled draft. -/
theorem regression_iff_indicator [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := by
  sorry

/-- Theorem 5: feasible model is a valid regression upper certificate without D. Source-reviewed uncompiled draft. -/
theorem indicatorRegression_sound [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) (h : IndicatorRegression (R := by
  sorry

/-- Section 4: nonnegative objective. Source-reviewed uncompiled draft. -/
theorem distance_nonneg [Nonempty C] (x y : C → ℝ) :
    0 ≤ tropicalDistance x y := by
  sorry

/-- Section 4: row containment and nonempty finite presentation. Source-reviewed uncompiled draft. -/
theorem row_mem_stiefel [Nonempty (Matching R C)] (A : R → C → ℝ) (i₀ : R) :
    InStiefel A (A i₀) := by
  sorry

/-- Section 4: constructive nonempty finite-cost feasible set. Source-reviewed uncompiled draft. -/
theorem regression_has_finite_bound [Nonempty R] [Nonempty C]
    [Nonempty (Matching R C)] (x : I → C → ℝ) :
    RegressionFeasible (R := by
  sorry

/-- Theorem 5: exact Boolean index-set count. Source-reviewed uncompiled draft. -/
theorem selector_assignment_count (m r e : ℕ) :
    Fintype.card (Fin m → Fin e → Fin r → Fin e → Bool) = 2 ^ (m * e * r * e) := by
  sorry

end StiefelRegressionChallenge
