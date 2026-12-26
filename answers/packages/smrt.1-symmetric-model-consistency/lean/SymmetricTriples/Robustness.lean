import SymmetricTriples.Main

open scoped BigOperators

namespace SymmetricTriples

theorem pairwise_perturbation {q ε : ℝ} {p w : PatternData ℝ}
    (hq : 0 < q) (hw : mass w = 1)
    (hac : 2 * ε < pairAgreement p .ab - pairAgreement p .ac)
    (hbc : 2 * ε < pairAgreement p .ab - pairAgreement p .bc)
    (hsignal : q * ε < q * pairAgreement p .ab - 1)
    (herror : ∀ c, |pairAgreement w c - pairAgreement p c| ≤ ε) :
    FavoursAB q w := by
  apply (favours_iff_agreement q w).2
  have hab := abs_le.mp (herror .ab)
  have hac' := abs_le.mp (herror .ac)
  have hbc' := abs_le.mp (herror .bc)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hw]
  nlinarith [mul_nonneg hq.le (show 0 ≤
    pairAgreement w .ab - pairAgreement p .ab + ε by linarith)]

theorem mass_mixture {ι : Type} [Fintype ι] (weight : ι → ℝ)
    (data : ι → PatternData ℝ) :
    mass (mixture weight data) = ∑ i, weight i * mass (data i) := by
  simp [mass, mixture, mul_add, Finset.sum_add_distrib]

/-- The complete observable condition is closed under every nonzero nonnegative finite mixture. -/
theorem mixture_favours {ι : Type} [Fintype ι] {q : ℝ}
    (weight : ι → ℝ) (data : ι → PatternData ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hnonzero : ∃ i, 0 < weight i)
    (hdata : ∀ i, FavoursAB q (data i)) :
    FavoursAB q (mixture weight data) := by
  classical
  obtain ⟨j, hj⟩ := hnonzero
  have h1 : (∑ i, weight i * (data i).ac) < ∑ i, weight i * (data i).ab := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hdata i).1.le (hweight i)
    · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hdata j).1 hj⟩
  have h2 : (∑ i, weight i * (data i).bc) < ∑ i, weight i * (data i).ab := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hdata i).2.1.le (hweight i)
    · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hdata j).2.1 hj⟩
  have h3 : (∑ i, weight i * mass (data i)) <
      ∑ i, weight i * (q * ((data i).same + (data i).ab)) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hdata i).2.2.le (hweight i)
    · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hdata j).2.2 hj⟩
  refine ⟨h1, h2, ?_⟩
  rw [mass_mixture]
  convert h3 using 1
  dsimp [mixture]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pair_kernel_positive {c r : ℝ} (t : ℝ) (hc : 0 < c) (hr : 0 ≤ r) :
    0 < pairKernel c r t := by
  unfold pairKernel
  apply div_pos
  · exact mul_pos (Real.exp_pos _) hc
  · linarith

theorem pair_kernel_decreases {c r s t : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hst : s < t) :
    pairKernel c r t < pairKernel c r s := by
  unfold pairKernel
  have he : Real.exp (-r * t) < Real.exp (-r * s) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right he hc) (by linarith)

/-- The stationary agreement baseline exceeds the uniform baseline. -/
theorem stationary_baseline {q : ℕ} (hq : 0 < q) (π : Fin q → ℝ)
    (hπ : ∑ i, π i = 1) : 1 / (q : ℝ) ≤ ∑ i, π i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := π)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hq']
  simpa [hπ, mul_comm] using h

/-- Every positive finite spectral mixture is strictly informative at every finite age. -/
theorem spectral_agreement_order {ι : Type} [Fintype ι] {base c s t : ℝ}
    (weight rate : ι → ℝ) (hc : 0 < c) (hst : s < t)
    (hw : ∀ i, 0 ≤ weight i) (hr : ∀ i, 0 < rate i)
    (hne : ∃ i, 0 < weight i) :
    base < spectralAgreement base c weight rate t ∧
      spectralAgreement base c weight rate t < spectralAgreement base c weight rate s := by
  classical
  obtain ⟨j, hj⟩ := hne
  have hspos : 0 < ∑ i, weight i * pairKernel c (rate i) t := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hw i) (pair_kernel_positive t hc (hr i).le).le
    · exact ⟨j, Finset.mem_univ j,
        mul_pos hj (pair_kernel_positive t hc (hr j).le)⟩
  have hlt : (∑ i, weight i * pairKernel c (rate i) t) <
      ∑ i, weight i * pairKernel c (rate i) s := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (pair_kernel_decreases hc (hr i) hst).le (hw i)
    · exact ⟨j, Finset.mem_univ j,
        mul_lt_mul_of_pos_left (pair_kernel_decreases hc (hr j) hst) hj⟩
  constructor <;> dsimp [spectralAgreement] <;> linarith

/-- An exact spectral pair-marginal certificate implies the likelihood criterion.
The joint distribution need not itself belong to a single-tree symmetric model. -/
theorem spectral_certificate_favours {ι : Type} [Fintype ι]
    {q base c s t : ℝ} (weight rate : ι → ℝ) (w : PatternData ℝ)
    (hq : 0 < q) (hbase : 1 ≤ q * base) (hc : 0 < c) (hst : s < t)
    (hweight : ∀ i, 0 ≤ weight i) (hrate : ∀ i, 0 < rate i)
    (hne : ∃ i, 0 < weight i) (hmass : mass w = 1)
    (hab : pairAgreement w .ab = spectralAgreement base c weight rate s)
    (hac : pairAgreement w .ac = spectralAgreement base c weight rate t)
    (hbc : pairAgreement w .bc = spectralAgreement base c weight rate t) :
    FavoursAB q w := by
  have h := spectral_agreement_order (base := base) weight rate hc hst hweight hrate hne
  apply (favours_iff_agreement q w).2
  rw [hab, hac, hbc, hmass]
  refine ⟨h.2, h.2, ?_⟩
  have hbs : base < spectralAgreement base c weight rate s := lt_trans h.1 h.2
  nlinarith [mul_pos hq (sub_pos.mpr hbs)]

/-- A strict early-coalescence component plus the common ancestral tail suffices;
the tail need not be exponential or have a constant coalescence rate. -/
theorem early_component_favours {q base early tail α : ℝ} (w : PatternData ℝ)
    (hq : 0 < q) (hbase : 1 ≤ q * base) (hbt : base < tail)
    (het : tail < early) (hα : 0 < α) (hα1 : α ≤ 1) (hmass : mass w = 1)
    (hab : pairAgreement w .ab = α * early + (1 - α) * tail)
    (hac : pairAgreement w .ac = tail) (hbc : pairAgreement w .bc = tail) :
    FavoursAB q w := by
  have hgap : tail < α * early + (1 - α) * tail := by
    nlinarith [mul_pos hα (sub_pos.mpr het)]
  apply (favours_iff_agreement q w).2
  rw [hab, hac, hbc, hmass]
  refine ⟨hgap, hgap, ?_⟩
  have hbetter : base < α * early + (1 - α) * tail := lt_trans hbt hgap
  nlinarith [mul_pos hq (sub_pos.mpr hbetter)]

end SymmetricTriples
