module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem group_rates {d : ℕ} (L : Frame d) (a : ℝ) (Q : Fin (d+1) → Block d)
    (xs : Level (d+1)) (s : ℝ) (t : Vec d) :
    listRate L a Q xs (s⁻¹ • t) =
      mixedRate L a Q (fun i => (counts xs i : ℝ) / s^2) t := by
  rw [listRate, Finset.sum_list_map_count, mixedRate]
  calc
    _ = ∑ i ∈ xs.toFinset, (counts xs i : ℝ) / s^2 * rateForm L a (Q i) t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [nsmul_eq_mul, rate_smul, inv_pow, ← mul_assoc, ← div_eq_mul_inv]
      rfl
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [List.mem_toFinset] at hi
      simp [counts, List.count_eq_zero_of_not_mem hi]

private theorem exp_neg_gap {u v m D : ℝ} (hu : m ≤ u) (hv : m ≤ v) (hd : |u - v| ≤ D) :
    ‖(Real.exp (-u) : ℂ) - (Real.exp (-v) : ℂ)‖ ≤ D * Real.exp (-m) := by
  have bound {x y : ℝ} (hx : m ≤ x) (h : y - x ≤ D) :
      Real.exp (-x) - Real.exp (-y) ≤ D * Real.exp (-m) := by
    calc
      _ = (1 - Real.exp (x-y)) * Real.exp (-x) := by
        rw [sub_mul, one_mul, ← Real.exp_add, show x-y + -x = -y by ring]
      _ ≤ D * Real.exp (-x) := mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp (x-y), h]) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx))
        ((abs_nonneg _).trans hd)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨bound hu (abs_sub_le_iff.mp hd).2, bound hv (abs_sub_le_iff.mp hd).1⟩

theorem replace_types {d : ℕ} {L : Frame d} {a c A : ℝ} {Q : Fin (d+1) → Block d}
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    {π : Vec (d+1)} (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1)
    {s : ℝ} (hs : 0 < s) {xs : Level (d+1)} (hlen : (xs.length:ℝ) = s^2)
    (t : Vec d) (hw : inDomain a (s⁻¹ • t)) :
    ‖(Real.exp (-listRate L a Q xs (s⁻¹ • t)) : ℂ) -
      (Real.exp (-mixedRate L a Q π t) : ℂ)‖ ≤
      A * imbalance π s xs * ‖t‖^2 * Real.exp (-(c * ‖t‖^2)) := by
  let p := fun i => (counts xs i : ℝ) / s^2
  have hmass : ∑ i, p i = 1 := by
    have hsum : ∑ i, counts xs i = xs.length := by
      simpa [counts] using (Multiset.sum_count_eq_card (s := Finset.univ)
        (m := (xs : Multiset (Fin (d+1)))) (fun i _ => Finset.mem_univ i))
    unfold p
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum, hlen, div_self (sq_pos_of_pos hs).ne']
  have hrate (i) :
      c * ‖t‖^2 ≤ rateForm L a (Q i) t ∧ rateForm L a (Q i) t ≤ A * ‖t‖^2 := by
    obtain ⟨_, hlo, hhi, _⟩ := hQ i _ hw
    rw [rate_smul, inv_pow, inv_mul_eq_div, norm_rescale hs, div_pow, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (sq_pos_of_pos hs)] at hlo hhi
    exact ⟨hlo, hhi⟩
  have havg (r : Vec (d+1)) (hr : ∀ i, 0 ≤ r i) (hr' : ∑ i, r i = 1) :
      c * ‖t‖^2 ≤ mixedRate L a Q r t := by
    calc
      _ = ∑ i, r i * (c * ‖t‖^2) := by rw [← Finset.sum_mul, hr', one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrate i).1 (hr i)
  rw [group_rates]
  refine exp_neg_gap (havg p (fun _ => by unfold p; positivity) hmass)
    (havg π (fun i => (hπ i).le) hπ') ?_
  unfold mixedRate
  rw [← Finset.sum_sub_distrib, imbalance, mul_comm A, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨(neg_nonpos.mpr (mul_nonneg hA.le (sq_nonneg _))).trans
    ((mul_nonneg hc.le (sq_nonneg _)).trans (hrate i).1), (hrate i).2⟩

end CriticalCensus
