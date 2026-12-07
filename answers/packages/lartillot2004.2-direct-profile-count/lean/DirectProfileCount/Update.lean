module

public import DirectProfileCount.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset

namespace DirectProfileCount

private theorem sum_join_factors (sizes : List ℕ) (gamma multiplier : ℝ) :
    (sizes.map (fun b : ℕ => ((b : ℝ) + gamma) * multiplier)).sum =
      ((sizes.sum : ℝ) + gamma * sizes.length) * multiplier := by
  induction sizes with
  | nil => simp
  | cons b sizes ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add,
      List.length_cons, Nat.cast_succ]; ring

theorem extension_weights_sum (gamma : ℝ) (terminal : ℕ → ℝ) (sizes : List ℕ)
    (m : ℕ) :
    ((sizes.map (fun b => joinWeight gamma terminal sizes.sum sizes.length b m)).sum +
      birthWeight gamma terminal sizes.sum sizes.length m) =
        suffixWeight gamma terminal sizes.sum sizes.length (m + 1) := by
  simp only [joinWeight, birthWeight, sum_join_factors, suffixWeight]

theorem completion_telescopes (m : ℕ) (suffix : ℕ → ℝ) (gain : ℕ → ℝ)
    (h : ∀ i ≤ m, 0 < suffix i) :
    (∏ i ∈ Finset.range m, (gain i * suffix (i + 1) / suffix i)) =
      suffix m / suffix 0 * ∏ i ∈ Finset.range m, gain i := by
  induction m with
  | zero => simp [div_self (h 0 (le_refl _)).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun i hi => h i (hi.trans (Nat.le_succ _))),
      Finset.prod_range_succ]
    field_simp [(h 0 (Nat.zero_le _)).ne', (h m (Nat.le_succ _)).ne']

theorem accepted_flow_symmetric (qOld qNew oldLikelihood newLikelihood : ℝ)
    (ho : 0 < oldLikelihood) (hn : 0 < newLikelihood) :
    qOld * oldLikelihood * qNew * accepts oldLikelihood newLikelihood =
      qNew * newLikelihood * qOld * accepts newLikelihood oldLikelihood := by
  have hweight (a b : ℝ) (ha : 0 < a) : a * accepts a b = min a b := by
    rw [accepts, mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']
  calc
    _ = (qOld * qNew) * (oldLikelihood * accepts oldLikelihood newLikelihood) := by ring
    _ = (qOld * qNew) * (newLikelihood * accepts newLikelihood oldLikelihood) := by
      rw [hweight _ _ ho, hweight _ _ hn, min_comm]
    _ = _ := by ring

theorem full_refresh_pointwise (oldLikelihood newLikelihood : ℝ)
    (ho : 0 < oldLikelihood) (ho1 : oldLikelihood ≤ 1)
    (hn : 0 ≤ newLikelihood) (hn1 : newLikelihood ≤ 1) :
    newLikelihood ≤ accepts oldLikelihood newLikelihood := by
  refine le_min hn1 ((le_div_iff₀ ho).mpr ?_)
  simpa using mul_le_mul_of_nonneg_left ho1 hn

end DirectProfileCount
