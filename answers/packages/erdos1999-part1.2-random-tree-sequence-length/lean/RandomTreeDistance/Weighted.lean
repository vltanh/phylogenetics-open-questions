module
public import RandomTreeDistance.Defs
@[expose] public noncomputable section

open scoped BigOperators
open Filter MeasureTheory

namespace RandomTreeDistance

/-- A compatible split representation of an unrooted binary tree.
    The edge length is minus the logarithm of its sign correlation. -/
structure WeightedTree (V : Type) [Fintype V] [DecidableEq V] where
  splits : Finset (Finset V)
  length : Finset V → ℝ
  positive : ∀ S ∈ splits, 0 < length S
  proper : ∀ S ∈ splits, S.Nonempty ∧ S ≠ Finset.univ
  oriented : ∀ S ∈ splits, Sᶜ ∉ splits
  compatible : ∀ S ∈ splits, ∀ R ∈ splits,
    S ∩ R = ∅ ∨ S \ R = ∅ ∨ R \ S = ∅ ∨ (S ∪ R)ᶜ = ∅
  terminals : ∀ i : V, {i} ∈ splits ∨ ({i} : Finset V)ᶜ ∈ splits
  binary : splits.card + 3 = 2 * Fintype.card V

section WeightedTree

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def WeightedTree.distance (T : WeightedTree V) (i j : V) : ℝ :=
  ∑ S ∈ T.splits, if (i ∈ S ↔ j ∈ S) then 0 else T.length S

noncomputable def WeightedTree.diameter (T : WeightedTree V) : ℝ :=
  sSup (Set.range fun ij : V × V => T.distance ij.1 ij.2)

/-- Position from a of the branchpoint for the three leaves a, b, and u. -/
noncomputable def WeightedTree.attachment (T : WeightedTree V) (a b u : V) : ℝ :=
  (T.distance a b + T.distance a u - T.distance b u) / 2

abbrev WeightedTree.Edge (T : WeightedTree V) := {S : Finset V // S ∈ T.splits}

abbrev WeightedTree.EdgeSigns (T : WeightedTree V) := T.Edge → Bool

noncomputable def WeightedTree.siteMass (T : WeightedTree V) (ω : T.EdgeSigns) : ℝ :=
  ∏ S : T.Edge, ((1 + Real.exp (-(T.length S.val)) * siteSign (ω S)) / 2)

noncomputable def WeightedTree.pairSign (T : WeightedTree V)
    (ω : T.EdgeSigns) (i j : V) : ℝ :=
  ∏ S : T.Edge, if (i ∈ S.val ↔ j ∈ S.val) then 1 else siteSign (ω S)

noncomputable def WeightedTree.siteSamplesMass (T : WeightedTree V) {k : ℕ}
    (ω : Fin k → T.EdgeSigns) : ℝ :=
  ∏ s : Fin k, T.siteMass (ω s)

noncomputable def WeightedTree.correlation (T : WeightedTree V) {k : ℕ}
    (ω : Fin k → T.EdgeSigns) (i j : V) : ℝ :=
  (∑ s : Fin k, T.pairSign (ω s) i j) / k

noncomputable def WeightedTree.sampleProbability (T : WeightedTree V) (k : ℕ)
    (event : (Fin k → T.EdgeSigns) → Prop) : ℝ := by
  classical
  exact ∑ ω ∈ Finset.univ.filter event, T.siteSamplesMass ω

noncomputable def WeightedTree.allFiniteProbability (T : WeightedTree V) (k : ℕ) : ℝ :=
  T.sampleProbability k fun ω => ∀ i j, i ≠ j → 0 < T.correlation ω i j

noncomputable def WeightedTree.goodMatrixProbability (T : WeightedTree V) (k : ℕ)
    (a : ℝ) : ℝ :=
  T.sampleProbability k fun ω => ∀ i j, i ≠ j →
    0 < T.correlation ω i j ∧
      |-Real.log (T.correlation ω i j) - T.distance i j| ≤ a / 16

end WeightedTree

/-- The weighted analogue of a conditional-recovery experiment, allowing
    continuous distributions of branch lengths. -/
structure WeightedExperiment where
  Model : ℕ → Type
  measurableModel : ∀ n, MeasurableSpace (Model n)
  law : ∀ n, @Measure (Model n) (measurableModel n)
  diameter : ∀ n, Model n → ℝ
  success : ∀ n, Model n → ℕ → ℝ
  minLength : ℕ → ℝ

noncomputable def WeightedExperiment.shortMass (E : WeightedExperiment) (n : ℕ)
    (d : ℝ) : ℝ :=
  (E.law n {t | 2 * E.diameter n t < d}).toReal

noncomputable def WeightedExperiment.jointSuccess (E : WeightedExperiment) (n k : ℕ) : ℝ :=
  letI := E.measurableModel n
  ∫ t, E.success n t k ∂(E.law n)

noncomputable def recoveryFailureBound (n k : ℕ) (a D : ℝ) : ℝ :=
  (n : ℝ)^2 * Real.exp (-(k : ℝ) * (min 1 a) ^ 2 * Real.exp (-2 * D) / 2048)

/-- The two algorithm interfaces used by the threshold transfer.
    The lower bound condition is the uniform conclusion from the all-pairs
    saturation theorem. The upper bound holds on the finite accuracy event. -/
def WeightedExperiment.thresholdBounds (E : WeightedExperiment) : Prop :=
  (∀ n, @IsProbabilityMeasure (E.Model n) (E.measurableModel n) (E.law n)) ∧
  (∀ n, 0 < E.minLength n) ∧
  (∀ n, @Measurable (E.Model n) ℝ (E.measurableModel n) _ (E.diameter n)) ∧
  (∀ n k, @Measurable (E.Model n) ℝ (E.measurableModel n) _ (fun t => E.success n t k)) ∧
  (∀ n t k, 0 ≤ E.success n t k ∧ E.success n t k ≤ 1) ∧
  (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ n t (k : ℕ), 0 < k →
    R ≤ E.diameter n t - Real.log k / 2 → E.success n t k ≤ ε) ∧
  (∀ n t k, 4 ≤ n → 0 < k →
    1 - recoveryFailureBound n k (E.minLength n) (E.diameter n t) ≤ E.success n t k)

end RandomTreeDistance
