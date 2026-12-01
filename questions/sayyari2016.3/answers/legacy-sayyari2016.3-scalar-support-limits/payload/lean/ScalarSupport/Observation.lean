import ScalarSupport.Bounds

namespace ScalarSupport

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Proposition 1.1: the published uncertainty likelihood, made explicit. -/
theorem observed_prob_formula (u : ℝ) (q : Fin 3 → ℝ) (t : Fin 3)
    (hq : (∑ j : Fin 3, q j) = 1) :
    observedProb u q t = ((1 - u) + 3 * u * q t) / 3 := by
  unfold observedProb mscProb
  simp_rw [mul_add, mul_ite, mul_zero]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hq, one_mul]
  ring

theorem msc_prob_vector (u : ℝ) (t : Fin 3) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ProbabilityVector (mscProb u t) := by
  constructor
  · intro j
    unfold mscProb
    split_ifs <;> linarith
  · unfold mscProb
    rw [Finset.sum_add_distrib]
    simp <;> ring

/-- Every valid normalized likelihood is the posterior from an actual finite channel. -/
theorem channel_realization (q : Fin 3 → ℝ) (hq : ProbabilityVector q) :
    (∀ j y, 0 ≤ binaryChannel q j y) ∧
    (∀ j, binaryChannel q j false + binaryChannel q j true = 1) ∧
    (∀ j, (q j / 3) / (∑ k : Fin 3, q k / 3) = q j) := by
  have hle : ∀ j, q j ≤ 1 := by
    intro j
    have hh := Finset.single_le_sum (fun k _ => hq.1 k) (Finset.mem_univ j)
    simpa [hq.2] using hh
  refine ⟨?_, ?_, ?_⟩
  · intro j y
    cases y <;> simp only [binaryChannel, ↓reduceIte]
    · linarith [hle j]
    · exact hq.1 j
  · intro j
    simp [binaryChannel]
  · intro j
    rw [← Finset.sum_div, hq.2]
    ring

/-- Every interior signal corresponds to a finite, strictly positive MSC branch length. -/
theorem positive_branch_realization (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ d : ℝ, 0 < d ∧ u = 1 - Real.exp (-d) := by
  refine ⟨-Real.log (1 - u), ?_, ?_⟩
  · have hh := Real.log_neg (by linarith : 0 < 1 - u) (by linarith : 1 - u < 1)
    linarith
  · rw [neg_neg, Real.exp_log (by linarith : 0 < 1 - u)]
    ring

theorem scalar_profile_sum (M : ℝ) (a x : ι → ℝ) (i : ι) :
    (∑ j : Fin 3, scalarProfile M a x i j) = 1 := by
  simp only [scalarProfile, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  unfold reportedSupport
  ring

theorem signal_interior (M : ℝ) (hM : 0 < M) : 0 < signal M ∧ signal M < 1 := by
  unfold signal
  constructor
  · exact div_pos hM (by linarith)
  · exact (div_lt_one (by linarith : 0 < M + 3)).2 (by linarith)

/-- Theorem 3.2(a): the reduction consists of valid, arbitrarily high reported supports. -/
theorem high_support_profile (K A ai x : ℝ) (hK : 2 ≤ K) (hA : 1 ≤ A)
    (hai : 1 ≤ ai) (haiA : ai ≤ A) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ProbabilityVector (scalarProfile (K * A) (fun _ : Unit => ai) (fun _ => x) ()) ∧
    1 - 1 / K ≤ reportedSupport (K * A) ai ∧
    (1 / 2 : ℝ) < reportedSupport (K * A) ai ∧
    (∀ j : Fin 3, j ≠ 0 →
      scalarProfile (K * A) (fun _ : Unit => ai) (fun _ => x) () j <
        reportedSupport (K * A) ai) := by
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A := by linarith
  have hM : 0 < K * A := mul_pos hK0 hA0
  have hb0 : 0 ≤ (ai - 1) / (K * A) := div_nonneg (by linarith) hM.le
  have hbK : (ai - 1) / (K * A) ≤ 1 / K := by
    apply (div_le_div_iff₀ hM hK0).2
    nlinarith
  have hbhalf : (ai - 1) / (K * A) < 1 / 2 := by
    apply (div_lt_div_iff₀ hM (by norm_num : (0 : ℝ) < 2)).2
    have hKA : 2 * A ≤ K * A := mul_le_mul_of_nonneg_right hK hA0.le
    nlinarith
  have hq1 : 0 ≤ (ai - 1) / (K * A) * x := mul_nonneg hb0 hx0
  have hq2 : 0 ≤ (ai - 1) / (K * A) * (1 - x) :=
    mul_nonneg hb0 (by linarith)
  have hq1le : (ai - 1) / (K * A) * x ≤ (ai - 1) / (K * A) := by
    nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hx1)]
  have hq2le : (ai - 1) / (K * A) * (1 - x) ≤ (ai - 1) / (K * A) := by
    nlinarith [mul_nonneg hb0 hx0]
  refine ⟨⟨?_, scalar_profile_sum _ _ _ _⟩, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp only [scalarProfile, Matrix.cons_val_zero,
      Matrix.cons_val_succ, reportedSupport] <;> linarith
  · unfold reportedSupport
    linarith
  · unfold reportedSupport
    linarith
  · intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · simp only [scalarProfile, Matrix.cons_val_succ, Matrix.cons_val_zero, reportedSupport]
      linarith
    · simp only [scalarProfile, Matrix.cons_val_succ, Matrix.cons_val_zero, reportedSupport]
      linarith

theorem reduction_locus_zero (M ai x : ℝ) (hM : 0 < M) :
    observedProb (signal M)
      (scalarProfile M (fun _ : Unit => ai) (fun _ => x) ()) 0 =
      (M + 2 - ai) / (M + 3) := by
  rw [observed_prob_formula _ _ _ (scalar_profile_sum _ _ _ _)]
  simp only [scalarProfile, Matrix.cons_val_zero, reportedSupport, signal]
  field_simp [ne_of_gt hM, ne_of_gt (show 0 < M + 3 by linarith)]
  ring

theorem reduction_locus_one (M ai x : ℝ) (hM : 0 < M) :
    observedProb (signal M)
      (scalarProfile M (fun _ : Unit => ai) (fun _ => x) ()) 1 =
      factor ai x / (M + 3) := by
  rw [observed_prob_formula _ _ _ (scalar_profile_sum _ _ _ _)]
  simp only [scalarProfile, Matrix.cons_val_succ, Matrix.cons_val_zero, signal, factor]
  field_simp [ne_of_gt hM, ne_of_gt (show 0 < M + 3 by linarith)]
  ring

theorem reduction_locus_two (M ai x : ℝ) (hM : 0 < M) :
    observedProb (signal M)
      (scalarProfile M (fun _ : Unit => ai) (fun _ => x) ()) 2 =
      factor ai (1 - x) / (M + 3) := by
  rw [observed_prob_formula _ _ _ (scalar_profile_sum _ _ _ _)]
  simp only [scalarProfile, Matrix.cons_val_succ, Matrix.cons_val_zero, signal, factor]
  field_simp [ne_of_gt hM, ne_of_gt (show 0 < M + 3 by linarith)]
  ring

theorem reduction_profiles (s : Finset ι) (M : ℝ) (a x : ι → ℝ) (hM : 0 < M) :
    profileProb s (signal M) (scalarProfile M a x) 0 =
      mainEvidence s M a / (M + 3)^s.card ∧
    profileProb s (signal M) (scalarProfile M a x) 1 =
      leftProduct s a x / (M + 3)^s.card ∧
    profileProb s (signal M) (scalarProfile M a x) 2 =
      rightProduct s a x / (M + 3)^s.card := by
  have h0 : ∀ i, observedProb (signal M) (scalarProfile M a x i) 0 =
      (M + 2 - a i) / (M + 3) := fun i => reduction_locus_zero M (a i) (x i) hM
  have h1 : ∀ i, observedProb (signal M) (scalarProfile M a x i) 1 =
      factor (a i) (x i) / (M + 3) := fun i => reduction_locus_one M (a i) (x i) hM
  have h2 : ∀ i, observedProb (signal M) (scalarProfile M a x i) 2 =
      factor (a i) (1 - x i) / (M + 3) := fun i => reduction_locus_two M (a i) (x i) hM
  simp only [profileProb, h0, h1, h2, Finset.prod_div_distrib, Finset.prod_const,
    mainEvidence, leftProduct, rightProduct, and_self]

/-- Theorem 3.2(b): the hardness model is the actual local posterior, with no hidden oracle. -/
theorem reduction_posterior (s : Finset ι) (M : ℝ) (a x : ι → ℝ) (hM : 0 < M) :
    localPosterior s (signal M) (scalarProfile M a x) =
      support (mainEvidence s M a) s a x := by
  have h := reduction_profiles s M a x hM
  have hD : (M + 3)^s.card ≠ 0 := pow_ne_zero _ (by linarith)
  unfold localPosterior
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, h.1, h.2.1, h.2.2]
  rw [← add_div, ← add_div]
  rw [div_div_div_cancel_right₀ hD]
  rfl

/-- Equation (2): the exact scalar-support change of variables for any known u. -/
theorem general_scalar_posterior (s : Finset ι) (u : ℝ) (r x : ι → ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) :
    localPosterior s u (fullProfile r x) =
      support (∏ i ∈ s, 1 + 3 * u * r i / (1 - u)) s
        (fun i => 1 + 3 * u * (1 - r i) / (1 - u)) x := by
  let M : ℝ := 3 * u / (1 - u)
  let a : ι → ℝ := fun i => 1 + M * (1 - r i)
  have hden : 0 < 1 - u := by linarith
  have hM : 0 < M := div_pos (by positivity) hden
  have hMu : signal M = u := by
    unfold signal
    apply (div_eq_iff (by linarith : M + 3 ≠ 0)).2
    dsimp [M]
    field_simp [ne_of_gt hden]
    ring
  have hbase : ∀ i, (a i - 1) / M = 1 - r i := by
    intro i
    dsimp [a]
    field_simp [ne_of_gt hM]
    ring
  have hprof : scalarProfile M a x = fullProfile r x := by
    funext i j
    fin_cases j <;>
      simp [scalarProfile, fullProfile, reportedSupport, hbase] <;> ring
  have hC : mainEvidence s M a = ∏ i ∈ s, 1 + 3 * u * r i / (1 - u) := by
    apply Finset.prod_congr rfl
    intro i hi
    dsimp [a, M]
    ring
  have ha : a = (fun i => 1 + 3 * u * (1 - r i) / (1 - u)) := by
    funext i
    dsimp [a, M]
    ring
  have hh := reduction_posterior s M a x hM
  rw [hMu, hprof, hC, ha] at hh
  exact hh

/-- The fixed NO image for nonsquare Product Partition inputs respects every cutoff. -/
theorem fixed_high_support_no :
    localPosterior (Finset.univ : Finset (Fin 1)) (1 / 2)
      (fun _ => ![1, 0, 0]) < (3 / 4 : ℝ) := by
  norm_num [localPosterior, profileProb, observedProb, mscProb,
    Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem mainEvidence_pos (s : Finset ι) (K A : ℝ) (a : ι → ℝ)
    (hK : 2 ≤ K) (hA : 1 ≤ A) (ha : ∀ i ∈ s, a i ≤ A) :
    0 < mainEvidence s (K * A) a := by
  apply Finset.prod_pos
  intro i hi
  have hKA : 2 * A ≤ K * A := mul_le_mul_of_nonneg_right hK (by linarith)
  linarith [ha i hi]

/-- Theorem 3.3: all-positive-branch, arbitrarily high-support reduction equivalence. -/
theorem high_support_reduction (s : Finset ι) (K A B : ℝ) (a : ι → ℝ)
    (hK : 2 ≤ K) (hA : 1 ≤ A) (ha : Ratios s a) (hmax : ∀ i ∈ s, a i ≤ A)
    (hB : 0 < B) (hP : totalProduct s a = B^2) :
    (∃ x : ι → ℝ, Cube s x ∧
      mainEvidence s (K * A) a / (mainEvidence s (K * A) a + 2 * B) ≤
        localPosterior s (signal (K * A)) (scalarProfile (K * A) a x)) ↔
      Balanced s a := by
  have hM : 0 < K * A := mul_pos (by linarith) (by linarith)
  simp_rw [reduction_posterior s (K * A) a _ hM]
  exact optimistic_threshold_iff _ B s a (mainEvidence_pos s K A a hK hA hmax) hB ha hP

end ScalarSupport
