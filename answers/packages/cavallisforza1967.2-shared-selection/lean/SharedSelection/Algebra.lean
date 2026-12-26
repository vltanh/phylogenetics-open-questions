module

public import SharedSelection.Defs

public section

open scoped BigOperators

namespace SharedSelection

private theorem rank_sum {n r : ℕ} (T : RootedTopology n)
    (w : Clade n → Fin r → ℝ) (variance : Fin r → ℝ) (i j : Fin n) :
    (∑ C ∈ T.clades, ∑ D ∈ T.clades, ∑ g, variance g * (indicator C i * w C g) *
      (indicator D j * w D g)) =
    environmental (cumulative T w) variance i j := by
  unfold environmental cumulative
  simp_rw [Finset.sum_comm (s := T.clades) (t := (Finset.univ : Finset (Fin r)))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem tip_covariance {n r : ℕ} (T : RootedTopology n) (b : Lengths n)
    (w : Clade n → Fin r → ℝ) (variance : Fin r → ℝ) :
    (fun i j => ∑ C ∈ T.clades, ∑ D ∈ T.clades,
      indicator C i * incrementCov b w variance C D * indicator D j) =
      covariance T b (cumulative T w) variance := by
  funext i j
  have expand (C D : Clade n) :
      indicator C i * incrementCov b w variance C D * indicator D j =
        (if C = D then b C * indicator C i * indicator C j else 0) +
          ∑ g, variance g * (indicator C i * w C g) * (indicator D j * w D g) := by
    unfold incrementCov
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · split <;> simp_all [mul_comm]
    · apply Finset.sum_congr rfl
      intro g _
      ring
  simp_rw [expand, Finset.sum_add_distrib, rank_sum]
  unfold covariance brownian
  congr 1
  apply Finset.sum_congr rfl
  intro C hC
  rw [Finset.sum_eq_single C]
  · simp
  · intro D _ hD
    simp [Ne.symm hD]
  · simp [hC]

theorem ou_depth_strict_mono (α σ H : ℝ) (ha : 0 < α) (hs : 0 < σ) :
    StrictMono (ouDepth α σ H) := by
  intro x y hxy
  unfold ouDepth
  apply mul_lt_mul_of_pos_left ?_ (by positivity)
  apply sub_lt_sub_right
  exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos ha (sub_pos.mpr hxy)])

theorem covariance_scale {n r : ℕ} (T : RootedTopology n) (b : Lengths n)
    (V : Exposure n r) (variance : Fin r → ℝ) (scale : ℝ) (i j : Fin n) :
    covariance T (fun C => scale * b C) V (fun g => scale * variance g) i j =
      scale * covariance T b V variance i j := by
  simp [covariance, brownian, environmental, mul_add, Finset.mul_sum, mul_assoc]

end SharedSelection
