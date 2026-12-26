import GuaranteeComparison.Defs

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open WithLp

namespace GuaranteeComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_entry_le_opNorm (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ ι := toLp 2 (Pi.single j 1)
  have he : ‖e‖ = 1 := by simp [e, PiLp.toLp_single]
  have hi : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A e) i = A i j := by
    simp [e, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  have h := (PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A e) i).trans
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm e)
  simpa [hi, he, Matrix.l2_opNorm_toEuclideanCLM, Real.norm_eq_abs] using h

/-- Entrywise absolute-value domination controls the genuine L2 operator norm. -/
theorem opNorm_le_of_abs_le (A B : Matrix ι ι ℝ)
    (h : ∀ i j, |A i j| ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.cstar_norm_def A]
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).opNorm_le_bound (norm_nonneg B) ?_
  intro x
  let y : EuclideanSpace ℝ ι := toLp 2 (fun i => |x i|)
  have hy : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [y, Real.norm_eq_abs]
  have hp (i : ι) : |(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x) i| ≤
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B y) i := by
    change |∑ j, A i j * x j| ≤ ∑ j, B i j * |x j|
    calc
      _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, B i j * |x j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
  have hn : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x‖ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B y‖ := by
    apply norm_le_norm_of_abs_le_abs
    intro i
    exact (hp i).trans (le_abs_self _)
  calc
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B y‖ := hn
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖ * ‖y‖ :=
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B).le_opNorm y
    _ = ‖B‖ * ‖x‖ := by rw [hy, Matrix.l2_opNorm_toEuclideanCLM]

theorem spike_symmetricZero (i j : ι) (hij : i ≠ j) (s : ℝ) :
    SymmetricZero (spike i j s) := by
  constructor
  · intro k l
    simp only [spike]
    congr 1
    apply propext
    tauto
  · intro k
    simp only [spike]
    split_ifs with h
    · rcases h with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
      all_goals exact (hij (hki.symm.trans hkj)).elim
    · rfl

theorem spike_opNorm (i j : ι) (hij : i ≠ j) (s : ℝ) :
    ‖spike i j s‖ = |s| := by
  apply le_antisymm
  · rw [Matrix.cstar_norm_def]
    refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (spike i j s)).opNorm_le_bound (abs_nonneg s) ?_
    intro x
    have hcoords (k : ι) : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (spike i j s) x) k =
        if k = i then s * x j else if k = j then s * x i else 0 := by
      by_cases hki : k = i
      · subst k
        simp [Matrix.toEuclideanCLM_toLp, spike, Matrix.mulVec, dotProduct, hij, hij.symm]
      · by_cases hkj : k = j
        · subst k
          simp [Matrix.toEuclideanCLM_toLp, spike, Matrix.mulVec, dotProduct, hij, hij.symm]
        · simp [Matrix.toEuclideanCLM_toLp, spike, Matrix.mulVec, dotProduct, hki, hkj]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hpair : x i ^ 2 + x j ^ 2 ≤ ∑ k, x k ^ 2 := by
      calc
        _ = ∑ k ∈ ({i, j} : Finset ι), x k ^ 2 := by simp [hij]
        _ ≤ ∑ k ∈ (Finset.univ : Finset ι), x k ^ 2 := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => sq_nonneg (x k))
        _ = _ := by simp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hcoords]
    have hsum : (∑ k, (if k = i then s * x j else if k = j then s * x i else 0) ^ 2) =
        s ^ 2 * (x i ^ 2 + x j ^ 2) := by
      calc
        _ = ∑ k, ((if k = i then (s * x j) ^ 2 else 0) +
            (if k = j then (s * x i) ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
    rw [hsum, mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact mul_le_mul_of_nonneg_left hpair (sq_nonneg s)
  · have h := abs_entry_le_opNorm (spike i j s) i j
    simpa [spike] using h

theorem row_lower_le_opNorm [Nonempty ι] (A : Matrix ι ι ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hrow : ∀ i, r ≤ ∑ j, A i j) : r ≤ ‖A‖ := by
  let x : EuclideanSpace ℝ ι := toLp 2 (fun _ => 1)
  have hx : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    have he := congrArg (fun v : EuclideanSpace ℝ ι => v (Classical.arbitrary ι)) hzero
    norm_num [x] at he
  have hdom : ‖r • x‖ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x‖ := by
    apply norm_le_norm_of_abs_le_abs
    intro i
    change |r * 1| ≤ |∑ j, A i j * 1|
    simpa [abs_of_nonneg hr] using (hrow i).trans (le_abs_self (∑ j, A i j))
  have hbound := hdom.trans ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    Matrix.l2_opNorm_toEuclideanCLM] at hbound
  exact (mul_le_mul_iff_left₀ hx).mp (by simpa [mul_comm] using hbound)

end GuaranteeComparison
