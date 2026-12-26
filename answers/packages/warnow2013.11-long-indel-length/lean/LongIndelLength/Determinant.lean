module

public import LongIndelLength.Model

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

/-- Theorem 1, determinant factorization of the joint law at a true homology. -/
theorem true_pair_determinant {q : ℕ} (stationary : Fin q → ℝ)
    (ancestralToA ancestralToB : JointTable q) :
    (jointTable stationary ancestralToA ancestralToB).det =
      (∏ i, stationary i) * ancestralToA.det * ancestralToB.det := by
  rw [jointTable, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  ring

private theorem determinant_product {q : ℕ} (A : JointTable q) :
    |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  classical
  let embed := fun σ : Equiv.Perm (Fin q) => (σ : Fin q → Fin q)
  have he : Function.Injective embed := fun _ _ h => Equiv.ext (congrFun h)
  rw [← Matrix.det_transpose, Matrix.det_apply', prod_univ_sum
    (fun _ : Fin q => (univ : Finset (Fin q))) (fun i j => |A i j|), Fintype.piFinset_univ]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image embed)) (fun f _ _ => prod_nonneg (fun _ _ => abs_nonneg _)))
  rw [sum_image he.injOn]
  apply sum_le_sum
  intro σ _
  rw [abs_mul, abs_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, embed]

private theorem determinant_row {q : ℕ} (A : JointTable q)
    (h : ∀ i, ∑ j, |A i j| ≤ 1) (i : Fin q) (row : Fin q → ℝ) :
    |(A.updateRow i row).det - A.det| ≤ ∑ j, |row j - A i j| := by
  have hd : (A.updateRow i (row - A i)).det = (A.updateRow i row).det - A.det := by
    rw [eq_sub_iff_add_eq]
    conv_lhs => rhs; rw [← Matrix.updateRow_eq_self A i]
    rw [← Matrix.det_updateRow_add, sub_add_cancel]
  rw [← hd]
  apply (determinant_product _).trans
  rw [← mul_prod_erase _ _ (mem_univ i), Matrix.updateRow_self]
  apply mul_le_of_le_one_right (sum_nonneg (fun _ _ => abs_nonneg _))
  apply prod_le_one₀ (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  intro j hj
  rw [Matrix.updateRow_ne (mem_erase.mp hj).1]
  exact h j

private theorem joint_row {q : ℕ} (A : JointTable q) (h : jointProbability A) (i : Fin q) :
    ∑ j, |A i j| ≤ 1 := by
  simp_rw [abs_of_nonneg (h.1 i _)]
  exact (single_le_sum (f := fun k => ∑ j, A k j)
    (fun k _ => sum_nonneg (fun j _ => h.1 k j)) (mem_univ i)).trans_eq h.2

/-- Theorem 1, telescope the row changes in normalized joint matrices. -/
theorem determinant_lipschitz {q : ℕ} (left right : JointTable q)
    (hLeft : jointProbability left) (hRight : jointProbability right) :
    |left.det - right.det| ≤ entrywiseDist left right := by
  let B := fun s : Finset (Fin q) => Matrix.of fun i => if i ∈ s then left i else right i
  have hrow (s : Finset (Fin q)) (i : Fin q) : ∑ j, |B s i j| ≤ 1 := by
    by_cases hi : i ∈ s
    · simpa [B, hi] using joint_row left hLeft i
    · simpa [B, hi] using joint_row right hRight i
  suffices ∀ s : Finset (Fin q), |(B s).det - right.det| ≤
      ∑ i ∈ s, ∑ j, |left i j - right i j| by
    have he : B univ = left := by ext; simp [B]
    simpa only [he, entrywiseDist] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : B ∅ = right := by ext; simp [B]
    simp [he]
  | @insert i s hi ih =>
    have he : B (insert i s) = (B s).updateRow i (left i) := by
      ext k j
      by_cases hk : k = i
      · subst k
        simp [B]
      · simp [B, hk]
    rw [he, sum_insert hi]
    apply (abs_sub_le _ (B s).det _).trans
    apply add_le_add _ ih
    have hB : B s i = right i := ite_eq_right hi
    exact (determinant_row _ (hrow s) i (left i)).trans_eq (by rw [hB])

/-- Theorem 1. An entrywise error budget controls the determinant before taking logarithms. -/
theorem entry_perturbation {q : ℕ} (truth estimate : JointTable q)
    (hTruth : jointProbability truth) (hEstimate : jointProbability estimate)
    (u : ℝ) (hEntries : ∀ i j, |truth i j - estimate i j| ≤ u) :
    |truth.det - estimate.det| ≤ (q : ℝ)^2 * u := by
  apply (determinant_lipschitz truth estimate hTruth hEstimate).trans
  unfold entrywiseDist
  calc
    _ ≤ ∑ _i : Fin q, ∑ _j : Fin q, u := sum_le_sum fun i _ => sum_le_sum fun j _ => hEntries i j
    _ = _ := by simp; ring

private theorem log_window (x y rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w)
    (hFloor : rho ≤ x) (h : |x - y| ≤ rho * (1 - Real.exp (-w / 4))) :
    0 < y ∧ |-Real.log x - -Real.log y| ≤ w / 4 := by
  have hx := hRho.trans_le hFloor
  have hu : Real.exp (-w / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hh := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hFloor (sub_nonneg.mpr hu)))
  have hl : x * Real.exp (-w / 4) ≤ y := by linarith
  have hsum : 2 ≤ Real.exp (-w / 4) + Real.exp (w / 4) := by
    linarith [Real.add_one_le_exp (-w / 4), Real.add_one_le_exp (w / 4)]
  have hr : y ≤ x * Real.exp (w / 4) := by
    linarith [mul_le_mul_of_nonneg_left hsum hx.le]
  have hy := (mul_pos hx (Real.exp_pos _)).trans_le hl
  have h₁ := Real.log_le_log (mul_pos hx (Real.exp_pos _)) hl
  have h₂ := Real.log_le_log hy hr
  rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at h₁ h₂
  exact ⟨hy, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem entry_budget {q : ℕ} (hq : 0 < q) (rho w : ℝ) :
    (q : ℝ)^2 * entryTolerance q rho w = rho * (1 - Real.exp (-w / 4)) := by
  unfold entryTolerance
  field_simp

/-- Theorem 1, determinant to log-distance error. -/
theorem logdet_perturbation {q : ℕ} (truth estimate : JointTable q)
    (hTruth : jointProbability truth) (hEstimate : jointProbability estimate)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w)
    (hFloor : rho ≤ truth.det)
    (hEntries : ∀ i j, |truth i j - estimate i j| ≤ entryTolerance q rho w)
    (hq : 0 < q) :
    0 < estimate.det ∧ |logDet truth - logDet estimate| ≤ w / 4 := by
  apply log_window truth.det estimate.det rho w hRho hW hFloor
  exact (entry_perturbation _ _ hTruth hEstimate _ hEntries).trans_eq (entry_budget hq rho w)

/-- Theorem 1, comparison by four-point margins. -/
theorem quartet_order (trueSmall trueRival estimateSmall estimateRival width : ℝ)
    (hWidth : 0 < width) (hGap : 2 * width ≤ trueRival - trueSmall)
    (hSmall : |trueSmall - estimateSmall| ≤ width / 2)
    (hRival : |trueRival - estimateRival| ≤ width / 2) :
    estimateSmall < estimateRival := by
  obtain ⟨_, hs⟩ := abs_le.mp (show |estimateSmall - trueSmall| ≤ width / 2 by
    rwa [abs_sub_comm])
  obtain ⟨_, hr⟩ := abs_le.mp hRival
  linarith

private theorem mix_probability {q : ℕ} (Q : JointTable q) (hQ : jointProbability Q)
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) : jointProbability (independentMix Q r) := by
  constructor
  · intro i j
    apply add_nonneg (mul_nonneg hr.1 (hQ.1 i j))
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2)
      (sum_nonneg fun k _ => hQ.1 i k)) (sum_nonneg fun k _ => hQ.1 k j)
  · have hT : ∑ j, ∑ k, Q k j = 1 := (sum_comm).trans hQ.2
    simp only [independentMix, Matrix.of_apply, sum_add_distrib, ← mul_sum, hT, mul_one,
      hQ.2, add_sub_cancel]

/-- The determinant of a conditional mean with independent false matches. -/
theorem independent_mix_det {q : ℕ} (hq : 2 ≤ q) (Q : JointTable q) (hQ : jointProbability Q)
    (r : ℝ) : (independentMix Q r).det = r^(q-1) * Q.det := by
  by_cases hr : r = 0
  · subst r
    have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
    have h : independentMix Q 0 =
        Matrix.vecMulVec (fun i => ∑ k, Q i k) (fun j => ∑ k, Q k j) := by
      ext i j
      simp [independentMix, Matrix.vecMulVec]
    rw [h, Matrix.det_vecMulVec, zero_pow (show q - 1 ≠ 0 by omega), zero_mul]
  let u : Fin q → ℝ := fun _ => 1
  let v : Fin q → ℝ := fun j => (1 - r) / r * (∑ k, Q k j)
  have h : independentMix Q r =
      r • (Q * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v)) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    ext i j
    simp only [independentMix, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, u,
      one_mul, Fintype.sum_unique, ← sum_mul, smul_eq_mul, v]
    field_simp
  have hv : v ⬝ᵥ u = (1 - r) / r := by
    have hT : ∑ j, ∑ k, Q k j = 1 := (sum_comm).trans hQ.2
    simp [dotProduct, u, v, ← mul_sum, hT]
  rw [h, Matrix.det_smul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    hv, Fintype.card_fin]
  have hpow : r^q = r^(q-1) * r := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ q by omega)]
  rw [hpow]
  field_simp
  ring

/-- Determinant maximization over a family containing a true submatching. -/
theorem selected_logdet {q : ℕ} {I : Type*} (hq : 2 ≤ q)
    (Q : JointTable q) (hQ : jointProbability Q)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hgood : ∃ i, r i = 1)
    (A : I → JointTable q) (hA : ∀ i, jointProbability (A i))
    (z : I) (hz : ∀ i, (A i).det ≤ (A z).det)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det)
    (hEntries : ∀ i a b, |independentMix Q (r i) a b - A i a b| ≤ entryTolerance q rho w) :
    0 < (A z).det ∧ |logDet Q - logDet (A z)| ≤ w / 4 := by
  have he (i : I) : |r i^(q-1) * Q.det - (A i).det| ≤ rho * (1 - Real.exp (-w / 4)) := by
    rw [← independent_mix_det hq Q hQ]
    exact (entry_perturbation _ _ (mix_probability Q hQ _ (hr i)) (hA i)
      _ (hEntries i)).trans_eq (entry_budget (by omega) rho w)
  obtain ⟨i, hi⟩ := hgood
  have hgood' := (abs_le.mp (he i)).2
  rw [hi, one_pow, one_mul] at hgood'
  have hbad := (abs_le.mp (he z)).1
  have hlt : r z^(q-1) * Q.det ≤ Q.det := mul_le_of_le_one_left (hRho.le.trans hFloor)
    (pow_le_one₀ (hr z).1 (hr z).2)
  apply log_window Q.det (A z).det rho w hRho hW hFloor
  exact abs_le.mpr ⟨by linarith, by linarith [hz i]⟩

end LongIndelLengthProof
