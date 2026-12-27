import KernelCalibration.Signal

namespace KernelCalibration
open scoped BigOperators

theorem interval_overlap_count (N i j : ℕ) :
    ((Finset.Ico i (i+N)) ∩ (Finset.Ico j (j+N))).card = overlap N i j := by
  rw [Finset.Ico_inter_Ico, Nat.card_Ico]
  unfold overlap
  rcases le_total i j with hij | hji
  · rw [max_eq_right hij, min_eq_left hij,
      min_eq_left (show i+N ≤ j+N by omega)]
    omega
  · rw [max_eq_left hji, min_eq_right hji,
      min_eq_right (show j+N ≤ i+N by omega)]
    omega

theorem overlap_as_squares (N m : ℕ) (c : Fin m → ℝ) :
    overlapForm N m c =
      ∑ p ∈ Finset.range (N+m), (intervalPool N m c p)^2 := by
  classical
  have count (i j : Fin m) :
      (∑ p ∈ Finset.range (N+m),
        (if i.val ≤ p ∧ p < i.val+N then (1:ℝ) else 0) *
        (if j.val ≤ p ∧ p < j.val+N then (1:ℝ) else 0)) =
      (overlap N i.val j.val : ℝ) := by
    have hs : (Finset.range (N+m)).filter (fun p =>
        (i.val ≤ p ∧ p < i.val+N) ∧ (j.val ≤ p ∧ p < j.val+N)) =
        Finset.Ico i.val (i.val+N) ∩ Finset.Ico j.val (j.val+N) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter, Finset.mem_Ico]
      omega
    have hm (p : ℕ) :
        (if i.val ≤ p ∧ p < i.val+N then (1:ℝ) else 0) *
        (if j.val ≤ p ∧ p < j.val+N then (1:ℝ) else 0) =
        if (i.val ≤ p ∧ p < i.val+N) ∧ (j.val ≤ p ∧ p < j.val+N)
        then (1:ℝ) else 0 := by
      split_ifs <;> simp_all
    simp_rw [hm]
    rw [← Finset.sum_filter]
    simp [hs, interval_overlap_count]
  unfold overlapForm
  simp_rw [← count]
  unfold intervalPool
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

theorem overlap_nonnegative (N m : ℕ) (c : Fin m → ℝ) :
    0 ≤ overlapForm N m c := by
  rw [overlap_as_squares]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem overlap_positive_definite (N m : ℕ) (hN : 0 < N) (c : Fin m → ℝ)
    (hc : ∃ j, c j ≠ 0) : 0 < overlapForm N m c := by
  classical
  let support := Finset.univ.filter fun j => c j ≠ 0
  have hs : support.Nonempty := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j := support.min' hs
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem support hs)).2
  have earlier (i : Fin m) (hi : i < j) : c i = 0 := by
    by_contra hne
    have hmin := Finset.min'_le support i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact (not_le_of_gt hi) hmin
  have hp : intervalPool N m c j.val = c j := by
    unfold intervalPool
    rw [Finset.sum_eq_single j]
    · simp [show j.val < j.val+N by omega]
    · intro i _ hij
      by_cases hil : i < j
      · simp [earlier i hil]
      · have hi : j.val < i.val := by
          have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
          omega
        simp [show ¬ i.val ≤ j.val by omega]
    · simp
  rw [overlap_as_squares]
  have hmem : j.val ∈ Finset.range (N+m) := by simp; omega
  have hb := Finset.single_le_sum (fun p _ => sq_nonneg (intervalPool N m c p)) hmem
  rw [hp] at hb
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hj) hb

end KernelCalibration
