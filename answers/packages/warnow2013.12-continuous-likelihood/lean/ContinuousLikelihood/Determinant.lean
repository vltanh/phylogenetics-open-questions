module

public import ContinuousLikelihood.Defs

@[expose] public noncomputable section

open scoped BigOperators
open Finset Matrix

namespace ContinuousLikelihood

private theorem det_le_column_product {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    |A.det| ≤ ∏ j, ∑ i, |A i j| := by
  classical
  rw [Matrix.det_apply', Fintype.prod_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum_of_injOn (fun σ : Equiv.Perm (Fin r) => (σ : Fin r → Fin r))
    (fun σ _ τ _ eq => Equiv.ext (congrFun eq)) (subset_univ _) ?_ ?_
  · intro σ _
    rw [abs_mul, abs_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · intro b _ _
    exact prod_nonneg fun _ _ => abs_nonneg _

private theorem column_le_one {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (hA : ProbabilityMatrix A) (j : Fin r) :
    ∑ i, |A i j| ≤ 1 := by
  simp_rw [abs_of_nonneg (hA.1 _ _)]
  have h := single_le_sum (f := fun j => ∑ i, A i j)
    (s := (univ : Finset (Fin r))) (fun j _ => sum_nonneg fun i _ => hA.1 i j) (mem_univ j)
  rw [sum_comm, hA.2] at h
  exact h

private def mixCols {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) (s : Finset (Fin r)) :
    Matrix (Fin r) (Fin r) ℝ := fun i j => if j ∈ s then A i j else B i j

private theorem mixed_column_le_one {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ)
    (hA : ProbabilityMatrix A) (hB : ProbabilityMatrix B) (s : Finset (Fin r)) (j : Fin r) :
    ∑ i, |mixCols A B s i j| ≤ 1 := by
  by_cases h : j ∈ s
  · simpa [mixCols,h] using column_le_one A hA j
  · simpa [mixCols,h] using column_le_one B hB j

private theorem one_column_step {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ)
    (hA : ProbabilityMatrix A) (hB : ProbabilityMatrix B) (s : Finset (Fin r)) (j : Fin r) (hj : j ∉ s) :
    |(mixCols A B (insert j s)).det - (mixCols A B s).det| ≤ ∑ i, |A i j - B i j| := by
  classical
  let mixed := mixCols A B s
  let diff := mixed.updateCol j (fun i => A i j - B i j)
  have updA : mixed.updateCol j (fun i => A i j) = mixCols A B (insert j s) := by
    ext i col
    by_cases h : col = j
    · subst col; simp [mixed,mixCols]
    · simp [h, mixed, mixCols]
  have updB : mixed.updateCol j (fun i => B i j) = mixed := by
    ext i col
    by_cases h : col = j
    · subst col; simp [mixed,mixCols,hj]
    · exact updateCol_ne h
  have determinant : (mixCols A B (insert j s)).det - mixed.det = diff.det := by
    have eq := Matrix.det_updateCol_add mixed j (fun i => A i j - B i j) (fun i => B i j)
    have addCols : (fun i => A i j - B i j) + (fun i => B i j) = fun i => A i j := by
      funext i
      simp
    rw [addCols,updA,updB] at eq
    change _ = (mixed.updateCol j (fun i => A i j - B i j)).det
    linarith
  have same : (∑ i, |diff i j|) = ∑ i, |A i j - B i j| := by simp [diff]
  have others (c : Fin r) (hc : c ∈ (univ : Finset (Fin r)) \ {j}) : ∑ i, |diff i c| ≤ 1 := by
    have ne : c ≠ j := fun eq => (mem_sdiff.mp hc).2 (mem_singleton.mpr eq)
    simpa [diff, updateCol_ne ne, mixed] using mixed_column_le_one A B hA hB s c
  rw [determinant]
  refine (det_le_column_product diff).trans ?_
  rw [prod_eq_mul_prod_sdiff_singleton j _ (by simp), same]
  have prodBound : (∏ c ∈ (univ : Finset (Fin r)) \ {j}, ∑ i, |diff i c|) ≤ 1 := by
    exact prod_le_one₀ (fun c _ => sum_nonneg fun i _ => abs_nonneg _) others
  simpa using mul_le_mul_of_nonneg_left prodBound (sum_nonneg fun i (_ : i ∈ univ) => abs_nonneg (A i j - B i j))

/-- Telescoping column changes bounds determinant error by entrywise absolute error.  Paper `eq:perturb`. -/
theorem probability_determinant_lipschitz (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℝ)
    (hA : ProbabilityMatrix A) (hB : ProbabilityMatrix B) :
    |A.det - B.det| ≤ ∑ i, ∑ j, |A i j - B i j| := by
  classical
  have all (s : Finset (Fin r)) : |(mixCols A B s).det - B.det| ≤ ∑ j ∈ s, ∑ i, |A i j - B i j| := by
    induction s using Finset.induction_on with
    | empty =>
      have h : mixCols A B ∅ = B := by ext i j; simp [mixCols]
      simp [h]
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact (abs_sub_le _ (mixCols A B s).det _).trans (add_le_add (one_column_step A B hA hB s j hj) ih)
  have h : mixCols A B univ = A := by ext i j; simp [mixCols]
  rw [sum_comm]
  simpa only [h] using all univ

end ContinuousLikelihood
