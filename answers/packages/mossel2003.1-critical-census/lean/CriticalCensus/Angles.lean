module

public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem angle_mean {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d) :
    P.avg (angle L s P t) = 0 := by
  have hcenter : ∑ y ∈ P.support, P.weight y • fluctuation s P y = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change P.avg (fun y => divided s y i - blockCenter s P i) = 0
    rw [P.avg_sub, P.avg_const, blockCenter, sub_self]
  calc
    _ = dotProduct t (L (∑ y ∈ P.support, P.weight y • fluctuation s P y)) := by
      simp only [FinLaw.avg, angle, map_sum, map_smul, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
    _ = 0 := by rw [hcenter, map_zero, dotProduct_zero]

theorem angle_bound {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, ∀ y ∈ P.support,
      |2 * Real.pi * angle L s P t y| ≤ A * ‖t‖ := by
  let v := fun y => L (fluctuation s P y)
  let B := fun y => ∑ i, |v y i|
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image P.support B
    (Finset.nonempty_of_sum_ne_zero (P.mass.trans_ne one_ne_zero))
  have hB : 0 ≤ B k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * Real.pi * (B k + 1), by positivity, fun t y hy => ?_⟩
  have hdot : |dotProduct t (v y)| ≤ B y * ‖t‖ := by
    unfold dotProduct B
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm t i) (abs_nonneg _)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_assoc (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (hdot.trans (mul_le_mul_of_nonneg_right
    ((hk y hy).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg t))) (by positivity)

theorem rate_bounds {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, 0 ≤ rateForm L s P t ∧ rateForm L s P t ≤ A * ‖t‖^2 := by
  obtain ⟨A, hA, hbound⟩ := angle_bound L s P
  refine ⟨A^2, by positivity, fun t => ?_⟩
  unfold rateForm
  constructor
  · exact (P.avg_const 0).symm.le.trans (P.avg_mono fun _ _ => by positivity)
  · refine le_trans (P.avg_mono ?_) (P.avg_const _).le
    intro y hy
    have h := pow_le_pow_left₀ (abs_nonneg _) (hbound t y hy) 2
    rw [sq_abs, mul_pow A] at h
    exact (half_le_self (sq_nonneg _)).trans h

theorem rate_smul {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (a : ℝ) (t : Vec d) :
    rateForm L s P (a • t) = a^2 * rateForm L s P t := by
  unfold rateForm
  rw [← P.avg_mul]
  refine P.avg_congr fun y _ => ?_
  rw [angle, angle, smul_dotProduct, smul_eq_mul]
  ring

end CriticalCensus
