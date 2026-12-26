module

public import InversionMoments.ProcessDefs

open scoped Classical

public section

namespace InversionMoments

open Finset

private theorem prefix_distance {L : ℕ} (K : ℕ) (x y : Fin L → ℝ)
    (hx : ∀ i, 0 ≤ x i) (e : ℝ) (he : 0 ≤ e) (hy : ∀ i, |y i - x i| ≤ e) :
    ∑ i, |(if i.val < K then max 0 (y i) else 0) - x i| ≤
      K * e + pathHeight x / (K+1) := by
  have hk : (0 : ℝ) < K+1 := by positivity
  have p (i : Fin L) :
      |(if i.val < K then max 0 (y i) else 0) - x i| ≤
      (if i.val < K then e else 0) + ((i.val + 1 : ℕ) : ℝ) * x i / (K+1) := by
    by_cases b : i.val < K
    · rw [ite_eq_left b, ite_eq_left b]
      refine le_add_of_le_of_nonneg ?_ (div_nonneg (mul_nonneg (by positivity) (hx i)) hk.le)
      rw [abs_le]
      constructor
      · linarith [(abs_le.mp (hy i)).1,le_max_right (0 : ℝ) (y i)]
      rw [sub_le_iff_le_add]
      exact max_le (add_nonneg he (hx i)) (sub_le_iff_le_add.mp (abs_le.mp (hy i)).2)
    rw [ite_eq_right b,ite_eq_right b,zero_add,zero_sub,abs_neg,abs_of_nonneg (hx i),
      le_div_iff₀ hk,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (hx i)
    exact_mod_cast Nat.succ_le_succ (le_of_not_gt b)
  refine (sum_le_sum fun i _ => p i).trans ?_
  rw [sum_add_distrib,← sum_div,← sum_filter,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  have q : (univ.filter (fun i : Fin L => i.val < K)).card ≤ K := by
    simpa using card_le_card_of_injOn (s := univ.filter (fun i : Fin L => i.val < K))
      (t := range K) Fin.val (fun i h => mem_range.mpr (mem_filter.mp h).2)
      Fin.val_injective.injOn
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) he

private theorem normalized_distance {L : ℕ} (x z : Fin L → ℝ)
    (hz : ∀ i, 0 ≤ z i) (d : ℝ)
    (h : ∑ i, |z i - x i| ≤ d) (hd : d < exposure x) :
    0 < exposure z ∧
    ∑ i, |z i / exposure z - x i / exposure x| ≤ 2 * d / exposure x := by
  have diff : |exposure x - exposure z| ≤ d := by
    rw [abs_sub_comm,exposure,exposure,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans h
  have hz' : 0 < exposure z := by linarith [(abs_le.mp diff).2]
  have hx : 0 < exposure x := lt_of_le_of_lt ((abs_nonneg _).trans diff) hd
  have p (i : Fin L) :
      |z i / exposure z - x i / exposure x| * exposure x ≤
      z i / exposure z * |exposure x - exposure z| + |z i - x i| := by
    rw [← abs_of_pos hx,← abs_mul, abs_of_pos hx]
    have eq : (z i / exposure z - x i / exposure x) * exposure x =
        z i / exposure z * (exposure x - exposure z) + (z i - x i) := by
      rw [sub_mul,div_mul_cancel₀ _ hx.ne',mul_sub,div_mul_cancel₀ _ hz'.ne']
      ring
    rw [eq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul,abs_of_nonneg (div_nonneg (hz i) hz'.le)]
  refine ⟨hz', (le_div_iff₀ hx).mpr ?_⟩
  rw [sum_mul]
  refine (sum_le_sum fun i _ => p i).trans ?_
  rw [sum_add_distrib,← sum_mul,← sum_div]
  have q : ∑ i, z i = exposure z := rfl
  rw [q,div_self hz'.ne',one_mul,two_mul]
  exact add_le_add diff h

theorem length_probability_error (L K : ℕ) (eta estimate : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (err : ℝ) (he : 0 ≤ err)
    (hEstimate : ∀ i, |estimate i - eta i| ≤ err)
    (hMass : K * err + pathHeight eta / (K+1) < exposure eta) :
    let z := fun i : Fin L => if i.val < K then max 0 (estimate i) else 0
    0 < exposure z ∧
    ∑ i, |z i / exposure z - eta i / exposure eta| ≤
      2 * (K * err + pathHeight eta / (K+1)) / exposure eta := by
  intro z
  have n (i : Fin L) : 0 ≤ z i := by
    unfold z
    split
    · exact le_max_left _ _
    exact le_rfl
  exact normalized_distance eta z n _ (prefix_distance K eta estimate hEta err he hEstimate) hMass

end InversionMoments
