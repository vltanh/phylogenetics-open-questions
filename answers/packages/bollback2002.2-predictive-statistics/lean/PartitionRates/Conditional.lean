module

public import PartitionRates.Defs

public section

open scoped BigOperators Classical

namespace PartitionRates

variable {Slot Pattern Parameter Outcome Mode : Type*}

private theorem likelihood_counts [Fintype Slot] [Fintype Pattern]
    (p : Pattern → ℝ) (sample : Slot → Pattern) :
    likelihood p sample = ∏ x, p x ^ counts sample x := by
  unfold likelihood counts
  rw [← Finset.prod_fiberwise' Finset.univ sample p]
  simp only [Finset.prod_const]

theorem constant_on_allocations [Fintype Slot] [Fintype Pattern]
    (p : Pattern → ℝ) (pool : Slot → Pattern) {sample : Slot → Pattern}
    (hs : sample ∈ allocations pool) : likelihood p sample = likelihood p pool := by
  have he := (Finset.mem_filter.mp hs).2
  simp only [likelihood_counts, he]

private theorem normalize_constant (support : Finset Outcome) (weight : Outcome → ℝ)
    {value : ℝ} (hvalue : value ≠ 0) (hc : ∀ y ∈ support, weight y = value) :
    normalize support weight = normalize support (fun _ => 1) := by
  funext y
  by_cases hy : y ∈ support
  · have hsum : ∑ z ∈ support, weight z = (support.card : ℝ) * value := by
      rw [Finset.sum_congr rfl hc]
      simp
    have hcard : (support.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨y, hy⟩).ne'
    simp only [normalize, hy, ite_true, hc y hy, hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
  · simp [normalize, hy]

/-- Conditioning iid slots on the pooled counts makes every allocation equiprobable. -/
theorem uniform_conditional [Fintype Slot] [Fintype Pattern]
    (p : Pattern → ℝ) (pool : Slot → Pattern) (hpos : 0 < likelihood p pool) :
    normalize (allocations pool) (likelihood p) = poolLaw pool := by
  exact normalize_constant _ _ hpos.ne' fun _ hs => constant_on_allocations p pool hs

/-- A predictive mixture preserves the uniform conditional allocation law. -/
theorem uniform_predictive [Fintype Slot] [Fintype Pattern] [Fintype Parameter]
    (prior : Parameter → ℝ) (p : Parameter → Pattern → ℝ) (pool : Slot → Pattern)
    (hprior : ∀ θ, 0 ≤ prior θ) (hnorm : ∑ θ, prior θ = 1)
    (hpos : ∀ θ, 0 < prior θ → 0 < likelihood (p θ) pool) :
    normalize (allocations pool) (fun y => ∑ θ, prior θ * likelihood (p θ) y) =
      poolLaw pool := by
  have hpositive : ∃ θ, 0 < prior θ := by
    by_contra! hn
    have hsum : (∑ θ, prior θ) ≤ 0 := Finset.sum_nonpos fun θ _ => hn θ
    linarith
  have hnonneg (θ : Parameter) : 0 ≤ prior θ * likelihood (p θ) pool := by
    rcases (hprior θ).eq_or_lt with h | h
    · simp [← h]
    · exact (mul_pos h (hpos θ h)).le
  obtain ⟨θ, hθ⟩ := hpositive
  have htotal : 0 < ∑ θ, prior θ * likelihood (p θ) pool :=
    Finset.sum_pos' (fun i _ => hnonneg i) ⟨θ, Finset.mem_univ _, mul_pos hθ (hpos θ hθ)⟩
  apply normalize_constant _ _ htotal.ne'
  intro sample hs
  exact Finset.sum_congr rfl fun i _ => by rw [constant_on_allocations (p i) pool hs]

/-- A positive decaying spectral mode makes mismatch strictly increasing in rate. -/
theorem spectral_mismatch_increases [Fintype Mode] (weight decay : Mode → ℝ)
    (distance : ℝ) (hd : 0 < distance) (hw : ∀ i, 0 < weight i)
    (hdecay : ∀ i, 0 ≤ decay i) (hchange : ∃ i, 0 < decay i) :
    StrictMono (mismatch weight decay distance) := by
  intro a b hab
  unfold mismatch
  apply sub_lt_sub_left
  obtain ⟨i, hi⟩ := hchange
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (hw j).le
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hab.le (mul_nonneg hd.le (hdecay j))
  · apply mul_lt_mul_of_pos_left _ (hw i)
    apply Real.exp_lt_exp.mpr
    rw [neg_lt_neg_iff, mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right hab (mul_pos hd hi)

end PartitionRates
