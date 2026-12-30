module

public import MigrationCounts.Tail

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {q : ℝ} {K : ℕ}

theorem lower_bound (hq : 0 ≤ q) (hK : ratio q K < 1) (l a : ℕ → ℝ)
    (hl : ∀ k, 0 ≤ l k) (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) (hle : ∀ k, l k ≤ a k) :
    0 ≤ lower q K l ∧ lower q K l ≤ blend q a := by
  have hs := weighted hq a ha
  have hnn : 0 ≤ prefixSum q K l := sum_nonneg fun i _ => mul_nonneg (wt_nn hq _) (hl i)
  refine ⟨div_nonneg hnn (normalizer_pos hq hK).le, ?_⟩
  refine div_le_div₀ (tsum_nonneg fun k => mul_nonneg (wt_nn hq k) (ha k).1) ?_
    (Real.exp_pos q) (normalizer_ge hq hK)
  exact (sum_le_sum (s := range (K+1)) fun k _ =>
    mul_le_mul_of_nonneg_left (hle k) (wt_nn hq k)).trans
    (hs.sum_le_tsum _ fun k _ => mul_nonneg (wt_nn hq k) (ha k).1)

theorem complement_upper (u : ℕ → ℝ) (hp : 0 < normalizer q K) :
    lower q K (fun k => 1 - u k) = 1 - upper q K u := by
  have ht : prefixSum q K (fun k => 1 - u k) = prefixMass q K - prefixSum q K u := by
    simp only [prefixSum, mul_sub, mul_one, sum_sub_distrib, prefixMass]
  rw [lower, ht, upper, eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', one_mul, normalizer]
  ring

theorem enclosure (hq : 0 ≤ q) (hK : ratio q K < 1) (l a u : ℕ → ℝ)
    (h : ∀ k, Encloses (l k) (a k) (u k)) :
    Encloses (lower q K l) (blend q a) (upper q K u) := by
  have ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1 :=
    fun k => ⟨(h k).1.trans (h k).2.1, (h k).2.2.1.trans (h k).2.2.2⟩
  have hc : ∀ k, 1 - a k ∈ Set.Icc (0:ℝ) 1 :=
    fun k => ⟨sub_nonneg.mpr (ha k).2, sub_le_self _ (ha k).1⟩
  have hl := lower_bound hq hK l a (fun k => (h k).1) ha (fun k => (h k).2.1)
  have hu := lower_bound hq hK (fun k => 1 - u k) (fun k => 1 - a k)
    (fun k => sub_nonneg.mpr (h k).2.2.2) hc (fun k => sub_le_sub_left (h k).2.2.1 _)
  have he := blend_add hq _ _ ha hc
  simp only [add_sub_cancel, blend, mul_one, (weights q).tsum_eq, div_self (Real.exp_pos q).ne'] at he
  rw [complement_upper u (normalizer_pos hq hK)] at hu
  refine ⟨hl.1, hl.2, ?_, by linarith [hu.1]⟩
  unfold blend at *
  linarith [hu.2]

theorem enclosure_width (hq : 0 ≤ q) (hK : ratio q K < 1) (l u : ℕ → ℝ)
    (ε : ℝ) (he : 0 ≤ ε) (h : ∀ k, u k - l k ≤ ε) :
    upper q K u - lower q K l ≤ ε + allowance q K := by
  have hw : prefixSum q K u - prefixSum q K l ≤ ε * prefixMass q K := by
    rw [prefixSum, prefixSum, ← sum_sub_distrib, prefixMass, mul_sum]
    apply sum_le_sum
    intro k _
    rw [← mul_sub, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (h k) (wt_nn hq k)
  rw [upper, lower, ← sub_div, allowance, div_le_iff₀ (normalizer_pos hq hK), add_mul,
    div_mul_cancel₀ _ (normalizer_pos hq hK).ne', normalizer]
  nlinarith [mul_nonneg he (cap_nn hq hK)]

theorem enclosure_exact_width (q : ℝ) (K : ℕ) (a : ℕ → ℝ) :
    upper q K a - lower q K a = allowance q K := by
  rw [upper, lower, ← sub_div, add_sub_cancel_left, allowance]

end MigrationCounts
