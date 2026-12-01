import GuaranteeComparison.TreeBounds

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator

namespace GuaranteeComparison

theorem snjRadius_nonneg (m : ℕ) (δ ξ : ℝ) (hδ : 0 < δ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) : 0 ≤ snjRadius m δ ξ := by
  have hfactor : 0 ≤ 1 - ξ ^ 2 := by nlinarith
  unfold snjRadius
  split_ifs <;> positivity

theorem snjRadius_le_simple (m : ℕ) (δ ξ : ℝ) (hm : 4 ≤ m)
    (hδ : 0 < δ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    snjRadius m δ ξ ≤ (1 / 2) * δ ^ 3 * (1 - ξ ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) / 2 := by linarith
  have hexp : 1 ≤ Real.log ((m : ℝ) / 2) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) hm2
  have hfactor : 0 ≤ 1 - ξ ^ 2 := by nlinarith
  unfold snjRadius
  split_ifs with hlow
  · have hbase0 : 0 ≤ 2 * δ ^ 2 := by positivity
    have hbase1 : 2 * δ ^ 2 ≤ 1 := by linarith
    have hp := Real.rpow_le_self_of_le_one hbase0 hbase1 hexp
    calc
      _ ≤ (1 / 4) * (2 * δ ^ 2) * δ * (1 - ξ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 4)) hδ.le) hfactor
      _ = _ := by ring
  · rfl

theorem scalar_factor_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < q * (1 + q) * (1 + q ^ 2) ∧ q * (1 + q) * (1 + q ^ 2) < 4 := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  have ha : 0 < 1 + q := by linarith
  have hb : 0 < 1 + q ^ 2 := by positivity
  have hprod : (1 + q) * (1 + q ^ 2) < 4 := by
    have h := mul_lt_mul (show 1 + q < 2 by linarith)
      (show 1 + q ^ 2 ≤ 2 by linarith) hb (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    exact h
  have hsmaller := mul_lt_mul_of_pos_right hq1 (mul_pos ha hb)
  refine ⟨by positivity, ?_⟩
  nlinarith

theorem simpleRadius_factorization (δ q : ℝ) (hq : q ≠ 0) :
    (1 / 2) * δ ^ 3 * (1 - (q ^ 2) ^ 2) =
      upperScale q * δ ^ 2 * (δ / 2 * (q * (1 + q) * (1 + q ^ 2))) := by
  unfold upperScale
  field_simp [hq]
  <;> ring

theorem universal_outer_gt_snj (T : Tripod) (δ ξ q : ℝ)
    (hm : 4 ≤ Fintype.card T.Leaves) (hδ0 : 0 < δ) (hδq : δ ≤ q ^ 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hqξ : q ^ 2 ≤ ξ) (hξ1 : ξ < 1)
    (hT : T.Valid δ (q ^ 2)) :
    snjRadius (Fintype.card T.Leaves) δ ξ < outerRadius T.kernel q := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hδ1 : δ < 1 := hδq.trans_lt hq2
  have hξ0 : 0 ≤ ξ := (sq_nonneg q).trans hqξ
  have hξsq : (q ^ 2) ^ 2 ≤ ξ ^ 2 :=
    (sq_le_sq₀ (sq_nonneg q) hξ0).mpr hqξ
  obtain ⟨hl, hu, hlu⟩ := scales q hq0 hq1
  obtain ⟨hf0, hf4⟩ := scalar_factor_bound q hq0 hq1
  have hfac : δ / 2 * (q * (1 + q) * (1 + q ^ 2)) < 2 * δ := by
    have h := mul_lt_mul_of_pos_left hf4 (show 0 < δ / 2 by positivity)
    nlinarith
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hscaled : 0 < upperScale q * δ ^ 2 := mul_pos hu hδsq
  have hsimple : snjRadius (Fintype.card T.Leaves) δ ξ ≤
      (1 / 2) * δ ^ 3 * (1 - (q ^ 2) ^ 2) := by
    apply (snjRadius_le_simple _ _ _ hm hδ0 hξ0 hξ1).trans
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [simpleRadius_factorization δ q hq0.ne'] at hsimple
  by_cases hsmall : δ ≤ 1 / 2
  · have hratio : δ / 2 * (q * (1 + q) * (1 + q ^ 2)) < 1 := by linarith
    have hlt := mul_lt_mul_of_pos_left hratio hscaled
    have hnorm := Tripod.opNorm_lower_cherry T δ (q ^ 2) hδ0 hT
    have hlast := mul_le_mul_of_nonneg_left hnorm hu.le
    calc
      _ ≤ upperScale q * δ ^ 2 * (δ / 2 * (q * (1 + q) * (1 + q ^ 2))) := hsimple
      _ < upperScale q * δ ^ 2 := by simpa using hlt
      _ ≤ outerRadius T.kernel q := hlast
  · have hratio : δ / 2 * (q * (1 + q) * (1 + q ^ 2)) < 2 := by linarith
    have hlt := mul_lt_mul_of_pos_left hratio hscaled
    have hnorm := Tripod.opNorm_lower_large T δ (q ^ 2) (le_of_not_ge hsmall) hT
    have hlast := mul_le_mul_of_nonneg_left hnorm hu.le
    calc
      _ ≤ upperScale q * δ ^ 2 * (δ / 2 * (q * (1 + q) * (1 + q ^ 2))) := hsimple
      _ < (upperScale q * δ ^ 2) * 2 := hlt
      _ = upperScale q * (2 * δ ^ 2) := by ring
      _ ≤ outerRadius T.kernel q := hlast

theorem tree_box_not_subset_snj (T : Tripod) (δ ξ q : ℝ)
    (hm : 4 ≤ Fintype.card T.Leaves) (hδ0 : 0 < δ) (hδq : δ ≤ q ^ 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hqξ : q ^ 2 ≤ ξ) (hξ1 : ξ < 1)
    (hT : T.Valid δ (q ^ 2)) :
    ¬(∀ E, AttesonBox T.kernel q E →
      SpectralBall (snjRadius (Fintype.card T.Leaves) δ ξ) E) := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  rw [box_subset_ball_iff T.kernel q _ (Tripod.kernel_symmetricZero T)
    (Tripod.kernel_nonneg T δ (q ^ 2) hδ0 hq2 hT) hq0 hq1]
  exact not_le.mpr (universal_outer_gt_snj T δ ξ q hm hδ0 hδq hq0 hq1 hqξ hξ1 hT)

/-- The complete comparison: reverse containment is impossible, and forward
containment has one exact scalar threshold, in both SNJ parameter regimes. -/
theorem tree_comparison (T : Tripod) (δ ξ q r : ℝ)
    (hm : 4 ≤ Fintype.card T.Leaves) (hδ0 : 0 < δ) (hδq : δ ≤ q ^ 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hqξ : q ^ 2 ≤ ξ) (hξ1 : ξ < 1)
    (hT : T.Valid δ (q ^ 2)) (hmin : IsOffdiagMinimum T.kernel r) :
    (¬(∀ E, AttesonBox T.kernel q E →
      SpectralBall (snjRadius (Fintype.card T.Leaves) δ ξ) E)) ∧
    ((∀ E, SpectralBall (snjRadius (Fintype.card T.Leaves) δ ξ) E →
      AttesonBox T.kernel q E) ↔
      snjRadius (Fintype.card T.Leaves) δ ξ ≤ innerRadius q r) := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  obtain ⟨i, j, hij, hval⟩ := hmin.2
  have hr : 0 < r := by
    rw [← hval]
    exact (Tripod.kernel_bounds T δ (q ^ 2) hδ0 hq2 hT i j hij).1
  refine ⟨tree_box_not_subset_snj T δ ξ q hm hδ0 hδq hq0 hq1 hqξ hξ1 hT, ?_⟩
  exact ball_subset_box_iff T.kernel q r _ (Tripod.kernel_symmetricZero T) hr hmin hq0 hq1
    (snjRadius_nonneg _ _ _ hδ0 ((sq_nonneg q).trans hqξ) hξ1)

end GuaranteeComparison
