module

public import ContactField.Defs

public section

open scoped BigOperators

namespace ContactField

theorem distinct_tips_emission (u : ℝ) (left right : Fin 20)
    (distinct : left ≠ right) :
    pairTipEmission u left right = (1 - u ^ 2) / 400 := by
  unfold pairTipEmission equalInputKernel
  have terms (a : Fin 20) :
      1 / 20 * ((if a = left then u else 0) + (1 - u) / 20) *
          ((if a = right then u else 0) + (1 - u) / 20) =
        (1 / 20 : ℝ) * ((1 - u) / 20) ^ 2 +
          (if a = left then u * (1 - u) / 400 else 0) +
          (if a = right then u * (1 - u) / 400 else 0) := by
    by_cases hl : a = left <;> by_cases hr : a = right
    · exact (distinct (hl.symm.trans hr)).elim
    · simp [hl, distinct]
      ring
    · simp [hr, distinct.symm]
      ring
    · simp [hl, hr]
      ring
  simp_rw [terms, Finset.sum_add_distrib]
  simp
  ring

private theorem slow_gap_bounds (n : ℕ) :
    0 < slowKernelGap (n + 1) ∧ slowKernelGap (n + 1) < 1 := by
  unfold slowKernelGap
  have hd : (1 : ℝ) < (2 : ℝ) ^ (12 * (n + 1) + 3) := calc
    1 < (2 : ℝ) ^ (1 : ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨one_div_pos.mpr (by positivity), (div_lt_one (by positivity)).mpr hd⟩

private theorem kernel_positive {u : ℝ} (low : 0 < u) (high : u < 1) (i j : Fin 20) :
    0 < equalInputKernel u i j := by
  unfold equalInputKernel
  split <;> linarith

private theorem emission_bounds {u : ℝ} (low : 0 < u) (high : u < 1) :
    0 < pairTipEmission u 0 1 ∧ pairTipEmission u 0 1 ≤ 1 := by
  rw [distinct_tips_emission u 0 1 (by decide)]
  constructor <;> nlinarith [sq_nonneg u, mul_pos low (sub_pos.mpr high)]

theorem positive_reduction_inputs {n : ℕ}
    (contacts : Finset (Fin (n + 1) × Fin (n + 1))) (ordered : orderedContacts contacts) :
    (reductionModel contacts).valid ∧
    (∀ i h, 0 < (reductionModel contacts).emission i h) ∧
    (∀ i j : Fin 20, 0 < equalInputKernel (1 / 2) i j ∧
      0 < equalInputKernel (1 - slowKernelGap (n + 1)) i j) := by
  obtain ⟨lo, hi⟩ := slow_gap_bounds n
  have low : 0 < 1 - slowKernelGap (n + 1) := by linarith
  have high : 1 - slowKernelGap (n + 1) < 1 := by linarith
  have em (i : Fin (n + 1)) (h : Bool) :
      0 < (reductionModel contacts).emission i h ∧
      (reductionModel contacts).emission i h ≤ 1 := by
    cases h
    · exact emission_bounds (by norm_num) (by norm_num)
    · exact emission_bounds low high
  refine ⟨?_, fun i h => (em i h).1, fun i j =>
    ⟨kernel_positive (by norm_num) (by norm_num) i j, kernel_positive low high i j⟩⟩
  refine ⟨fun _ => by norm_num [reductionModel], by norm_num [reductionModel],
    fun _ _ _ => by norm_num [reductionModel], fun _ _ => by norm_num [reductionModel],
    ?_, fun i h => ⟨(em i h).1.le, (em i h).2⟩⟩
  intro e he
  change e.1 < e.2 ∧ ∀ h h' : Bool, 0 < if h && h' then contactPenalty (n + 1) else 1
  refine ⟨ordered e he, ?_⟩
  intro h h'
  split <;> simp [contactPenalty]

end ContactField
