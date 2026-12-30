import DenseQnet.Main

set_option autoImplicit false
open scoped BigOperators

namespace DenseQnet

/-- Acceptance probability for a finite distribution of deterministic query trees. -/
noncomputable def acceptanceMass {σ ι : Type*} [Fintype σ]
    (weight : σ → ℝ) (trees : σ → DecisionTree ι) (input : ι → Bool) : ℝ :=
  ∑ seed, weight seed * (if (trees seed).eval input = true then 1 else 0)

/-- Probability that a specified coordinate is queried on the given input. -/
noncomputable def coordinateQueryMass {σ ι : Type*} [Fintype σ] [DecidableEq ι]
    (weight : σ → ℝ) (trees : σ → DecisionTree ι) (input : ι → Bool) (i : ι) : ℝ :=
  ∑ seed, weight seed * (if i ∈ (trees seed).queries input then 1 else 0)

/-- Expected number of distinct queried coordinates, counted on actual traces. -/
noncomputable def expectedDistinctQueries {σ ι : Type*} [Fintype σ] [DecidableEq ι]
    (weight : σ → ℝ) (trees : σ → DecisionTree ι) (input : ι → Bool) : ℝ :=
  ∑ seed, weight seed * (((trees seed).queries input).toFinset.card : ℝ)

/-- Coupling on the same deterministic tree: the acceptance indicators can differ
only if the changed coordinate was queried on the base input. -/
theorem mutant_indicator_bound {ι : Type*} [DecidableEq ι]
    (tree : DecisionTree ι) (i : ι) :
    (if tree.eval (fun _ => false) = true then (1 : ℝ) else 0) -
      (if tree.eval (fun j => decide (j = i)) = true then 1 else 0) ≤
      (if i ∈ tree.queries (fun _ => false) then 1 else 0) := by
  by_cases hi : i ∈ tree.queries (fun _ => false)
  · simp only [if_pos hi]
    split_ifs <;> norm_num
  · have heq := trace_indistinguishable tree (fun _ => false)
        (fun j => decide (j = i)) (by
      intro j hj
      have hne : j ≠ i := by
        intro he
        subst j
        exact hi hj
      simp [hne])
    simp [hi, heq]

/-- The coupling inequality is derived from actual traces and nonnegative weights;
it is not a supplied probabilistic premise. -/
theorem finite_randomized_coupling {σ ι : Type*} [Fintype σ] [DecidableEq ι]
    (weight : σ → ℝ) (trees : σ → DecisionTree ι)
    (hweight : ∀ seed, 0 ≤ weight seed) (i : ι) :
    acceptanceMass weight trees (fun _ => false) -
      acceptanceMass weight trees (fun j => decide (j = i)) ≤
      coordinateQueryMass weight trees (fun _ => false) i := by
  calc
    acceptanceMass weight trees (fun _ => false) -
        acceptanceMass weight trees (fun j => decide (j = i)) =
        ∑ seed, weight seed *
          ((if (trees seed).eval (fun _ => false) = true then 1 else 0) -
            (if (trees seed).eval (fun j => decide (j = i)) = true then 1 else 0)) := by
      simp [acceptanceMass, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ seed, weight seed *
        (if i ∈ (trees seed).queries (fun _ => false) then 1 else 0) := by
      apply Finset.sum_le_sum
      intro seed _
      exact mul_le_mul_of_nonneg_left (mutant_indicator_bound (trees seed) i)
        (hweight seed)
    _ = coordinateQueryMass weight trees (fun _ => false) i := rfl

private theorem sum_query_indicators {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List ι) :
    (∑ i : ι, if i ∈ xs then (1 : ℝ) else 0) = (xs.toFinset.card : ℝ) := by
  classical
  have hs : Finset.univ.filter (fun i => i ∈ xs) = xs.toFinset := by
    ext i
    simp
  calc
    (∑ i : ι, if i ∈ xs then (1 : ℝ) else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i => i ∈ xs), (1 : ℝ) := by
      rw [Finset.sum_filter]
    _ = (xs.toFinset.card : ℝ) := by simp [hs]

/-- Sum of coordinate-query probabilities equals the expected size of the actual
set of distinct queried coordinates. -/
theorem sum_query_masses {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (weight : σ → ℝ) (trees : σ → DecisionTree ι) (input : ι → Bool) :
    (∑ i : ι, coordinateQueryMass weight trees input i) =
      expectedDistinctQueries weight trees input := by
  unfold coordinateQueryMass expectedDistinctQueries
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro seed _
  rw [← Finset.mul_sum, sum_query_indicators]

/-- Full finite randomized query lower bound. The all-zero input is accepted with
probability at least 1-error; each one-coordinate mutation is accepted with
probability at most error. Every algorithm therefore queries at least
(1-2*error)*|ι| distinct coordinates in expectation on the base input. -/
theorem randomized_distinct_query_lower_bound {σ ι : Type*}
    [Fintype σ] [Fintype ι] [DecidableEq ι]
    (weight : σ → ℝ) (trees : σ → DecisionTree ι) (error : ℝ)
    (hweight : ∀ seed, 0 ≤ weight seed) (_htotal : ∑ seed, weight seed = 1)
    (hbase : 1 - error ≤ acceptanceMass weight trees (fun _ => false))
    (hmutant : ∀ i, acceptanceMass weight trees (fun j => decide (j = i)) ≤ error) :
    (Fintype.card ι : ℝ) * (1 - 2 * error) ≤
      expectedDistinctQueries weight trees (fun _ => false) := by
  have h := randomized_query_accounting (Finset.univ : Finset ι)
    (acceptanceMass weight trees (fun _ => false)) error
    (fun i => acceptanceMass weight trees (fun j => decide (j = i)))
    (coordinateQueryMass weight trees (fun _ => false)) hbase
    (fun i _ => hmutant i)
    (fun i _ => finite_randomized_coupling weight trees hweight i)
  simpa only [Finset.card_univ, sum_query_masses] using h

end DenseQnet
