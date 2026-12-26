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

/-- A sparse presentation stores finite entries in `A`; entries outside
`support` represent minus infinity, regardless of their stored placeholder. -/
def Supported (support : R → C → Prop) (f : Matching R C) : Prop :=
  ∀ i, support i (f i)

def SparseMaximum (support : R → C → Prop) (w : R → C → ℝ)
    (f : Matching R C) : Prop :=
  ∀ g, Supported support g → weight w g ≤ weight w f

def SparseLocalMaximum (support : R → C → Prop) (w : R → C → ℝ)
    (f : Matching R C) (j : C) : Prop :=
  ∀ g, Supported support g → Within f g j → weight w g ≤ weight w f

/-- Expanded maximal-minor circuits with unsupported assignments omitted.
Circuits with no supported assignment impose no condition, exactly as an
all-minus-infinity circuit does. Rank validity is supplied separately by
the existence of a supported row-complete matching. -/
def SparseCircuitCondition (support : R → C → Prop) (w : R → C → ℝ) : Prop :=
  ∀ f, Supported support f → ∀ j, ¬ Uses f j →
    SparseLocalMaximum support w f j →
      ∃ g, Supported support g ∧ Within f g j ∧ Uses g j ∧
        weight w f ≤ weight w g

def SparseLoopFree (support : R → C → Prop) (w : R → C → ℝ) : Prop :=
  ∀ j, ∃ f, Supported support f ∧ Uses f j ∧ SparseMaximum support w f

def SparseInStiefel (support : R → C → Prop) (A : R → C → ℝ)
    (y : C → ℝ) : Prop :=
  SparseCircuitCondition support (shifted A y)

noncomputable def completePresentation (support : R → C → Prop)
    (A : R → C → ℝ) (T : ℝ) : R → C → ℝ := by
  classical
  exact fun i j => if support i j then A i j else T

def truncationLevel (R : Type*) [Fintype R] (K B : ℝ) : ℝ :=
  -2 * (Fintype.card R : ℝ) * (K + B) - 1

def matrixBound (A : R → C → ℝ) : ℝ := ∑ i, ∑ j, |A i j|

def pointsBound (y : I → C → ℝ) : ℝ := ∑ i, ∑ j, |y i j|

/-- The full rank-valid extended-presentation problem, with genuine finite
fitted points and the original sum of tropical distances. -/
def SparseDistanceRegression [Nonempty C] (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (support : R → C → Prop) (A : R → C → ℝ) (f₀ : Matching R C)
      (y : I → C → ℝ),
    Supported support f₀ ∧ (∀ i, SparseInStiefel support A (y i)) ∧
      (∑ i, tropicalDistance (x i) (y i)) ≤ q

end StiefelRegression

namespace StiefelRegressionChallenge
open StiefelRegression

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

/-- Lemma 1: concrete alternating reachable-row switch. Kernel-checked target; background boundaries are documented in README. -/
theorem alternating_switch (w : R → C → ℝ) (f g : Matching R C)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  sorry

/-- Proposition 2: expanded Stiefel circuits iff covering maximum assignments. Kernel-checked target; background boundaries are documented in README. -/
theorem circuit_iff_loopFree [Nonempty (Matching R C)] (w : R → C → ℝ) :
    CircuitCondition w ↔ LoopFree w := by
  sorry

/-- Section 2: assignment weight after subtracting fitted coordinates. Kernel-checked target; background boundaries are documented in README. -/
theorem shifted_weight (A : R → C → ℝ) (y : C → ℝ) (f : Matching R C) :
    weight (shifted A y) f = weight A f - ∑ i, y (f i) := by
  sorry

/-- Equation (2): common offset for expanded maximal-minor terms. Kernel-checked target; background boundaries are documented in README. -/
theorem circuit_term_shift (A : R → C → ℝ) (y : C → ℝ)
    (f : Matching R C) (j : C) (total : ℝ)
    (hs : (∑ i, y (f i)) + y j = total) :
    weight A f + y j = weight (shifted A y) f + total := by
  sorry

/-- Theorem 3: exact tropical-distance epigraph. Kernel-checked target; background boundaries are documented in README. -/
theorem lossBound_iff_distance_le [Nonempty C] (x y : C → ℝ) (t : ℝ) :
    LossBound x y t ↔ tropicalDistance x y ≤ t := by
  sorry

/-- Theorem 3: total-distance sublevel equals epigraph sublevel. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_iff_distance [Nonempty C] (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ DistanceRegression (R := R) x q := by
  sorry

/-- Theorem 3: exact finite matching-branch reduction. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_iff_branch [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ BranchFeasible (R := R) x q := by
  sorry

/-- Section 4, eq:weak: rectangular assignment weak duality. Kernel-checked target; background boundaries are documented in README. -/
theorem weak_duality (w : R → C → ℝ) (a : R → ℝ) (b : C → ℝ)
    (hd : DualFeasible w a b) (f : Matching R C) :
    weight w f ≤ DualValue a b := by
  sorry

/-- Theorem 4: certificate soundness, without strong-duality hypothesis. Kernel-checked target; background boundaries are documented in README. -/
theorem dualCertificate_sound (w : R → C → ℝ)
    (hc : DualCertificate w) : LoopFree w := by
  sorry

/-- Theorem 4: shared-price certificates, assuming Background D explicitly. Kernel-checked target; background boundaries are documented in README. -/
theorem dualCertificate_iff (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    DualCertificate w ↔ LoopFree w := by
  sorry

/-- Theorem 5: Boolean selector model iff embedding certificate. Kernel-checked target; background boundaries are documented in README. -/
theorem indicator_iff_dualCertificate (w : R → C → ℝ) :
    IndicatorCertificate w ↔ DualCertificate w := by
  sorry

/-- Theorem 5: indicator model iff actual expanded Stiefel circuits, under D. Kernel-checked target; background boundaries are documented in README. -/
theorem indicator_iff_circuit [Nonempty (Matching R C)]
    (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    IndicatorCertificate w ↔ CircuitCondition w := by
  sorry

/-- Theorem 5: exact full indicator regression formulation, under D. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_iff_indicator [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ IndicatorRegression (R := R) x q := by
  sorry

/-- Theorem 5: feasible model is a valid regression upper certificate without D. Kernel-checked target; background boundaries are documented in README. -/
theorem indicatorRegression_sound [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) (h : IndicatorRegression (R := R) x q) :
    RegressionFeasible (R := R) x q := by
  sorry

/-- Section 4: nonnegative objective. Kernel-checked target; background boundaries are documented in README. -/
theorem distance_nonneg [Nonempty C] (x y : C → ℝ) :
    0 ≤ tropicalDistance x y := by
  sorry

/-- Section 4: row containment and nonempty finite presentation. Kernel-checked target; background boundaries are documented in README. -/
theorem row_mem_stiefel [Nonempty (Matching R C)] (A : R → C → ℝ) (i₀ : R) :
    InStiefel A (A i₀) := by
  sorry

/-- Section 4: constructive nonempty finite-cost feasible set. Kernel-checked target; background boundaries are documented in README. -/
theorem regression_has_finite_bound [Nonempty R] [Nonempty C]
    [Nonempty (Matching R C)] (x : I → C → ℝ) :
    RegressionFeasible (R := R) x (∑ i, tropicalDistance (x i) (fun _ => 0)) := by
  sorry

/-- Theorem 5: exact Boolean index-set count. Kernel-checked target; background boundaries are documented in README. -/
theorem selector_assignment_count (m r e : ℕ) :
    Fintype.card (Fin m → Fin e → Fin r → Fin e → Bool) = 2 ^ (m * e * r * e) := by
  sorry

/-- Section 5: alternating switching preserves sparse support. Kernel-checked target; background boundaries are documented in README. -/
theorem alternating_switch_supported (support : R → C → Prop)
    (w : R → C → ℝ) (f g : Matching R C)
    (hf : Supported support f) (hg : Supported support g)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Supported support f' ∧ Supported support g' ∧
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  sorry

/-- Section 5: sparse expanded circuits iff covering supported maximum assignments. Kernel-checked target; background boundaries are documented in README. -/
theorem sparse_circuit_iff_loopFree (support : R → C → Prop)
    (w : R → C → ℝ) (f₀ : Matching R C) (hf₀ : Supported support f₀) :
    SparseCircuitCondition support w ↔ SparseLoopFree support w := by
  sorry

/-- Theorem 6: supported assignment weights are unchanged. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_supported_weight (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (T : ℝ)
    (f : Matching R C) (hf : Supported support f) :
    weight (shifted (completePresentation support A T) y) f =
      weight (shifted A y) f := by
  sorry

/-- Theorem 6: every new assignment loses strictly on the entire box. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_new_assignment_loses (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ g : Matching R C) (hf₀ : Supported support f₀)
    (hg : ¬ Supported support g) :
    weight (shifted (completePresentation support A (truncationLevel R K B)) y) g <
      weight (shifted (completePresentation support A (truncationLevel R K B)) y) f₀ := by
  sorry

/-- Theorem 6: exact equality of maximum-assignment families on the box. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_maximum_iff (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ : Matching R C) (hf₀ : Supported support f₀) (f : Matching R C) :
    IsMaximum (shifted (completePresentation support A (truncationLevel R K B)) y) f ↔
      Supported support f ∧ SparseMaximum support (shifted A y) f := by
  sorry

/-- Theorem 6: exact equality of sparse and completed loci on the box. Kernel-checked target; background boundaries are documented in README. -/
theorem completion_locus_iff (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ : Matching R C) (hf₀ : Supported support f₀) :
    InStiefel (completePresentation support A (truncationLevel R K B)) y ↔
      SparseInStiefel support A y := by
  sorry

/-- Theorem 7: one explicit completion preserves all fitted points. Kernel-checked target; background boundaries are documented in README. -/
theorem finite_sample_completion (support : R → C → Prop)
    (A : R → C → ℝ) (f₀ : Matching R C) (hf₀ : Supported support f₀)
    (y : I → C → ℝ) (hy : ∀ i, SparseInStiefel support A (y i)) :
    ∀ i, InStiefel
      (completePresentation support A (truncationLevel R (matrixBound A) (pointsBound y)))
      (y i) := by
  sorry

/-- Theorem 7: sparse and finite loss sublevels coincide. Kernel-checked target; background boundaries are documented in README. -/
theorem sparse_regression_iff_finite [Nonempty C] [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    SparseDistanceRegression (R := R) x q ↔ DistanceRegression (R := R) x q := by
  sorry

/-- Theorem 7: full extended-entry problem equals indicator model under D. Kernel-checked target; background boundaries are documented in README. -/
theorem sparse_regression_iff_indicator [Nonempty C] [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    SparseDistanceRegression (R := R) x q ↔ IndicatorRegression (R := R) x q := by
  sorry

end StiefelRegressionChallenge
