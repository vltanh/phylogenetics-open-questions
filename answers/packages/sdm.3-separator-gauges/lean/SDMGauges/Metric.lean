import SDMGauges.Tree

namespace SDMGauges

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/- Two finite exact rational certificates.  No native evaluator or external
certificate is trusted: these are ordinary kernel-reduction proof drafts. -/
theorem base_metric : MetricMatrix (rationalOutput 0) := by
  unfold MetricMatrix
  decide +kernel

theorem half_metric : MetricMatrix (rationalOutput (1 / 2)) := by
  unfold MetricMatrix
  decide +kernel

theorem convex_metric {α : Type*} (d e : α → α → ℚ)
    (hd : MetricMatrix d) (he : MetricMatrix e) («λ» : ℚ)
    (hweight : 0 < «λ») (hweight1 : «λ» ≤ 1) : MetricMatrix (convexMatrix d e «λ») := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    simp [convexMatrix, hd.1, he.1]
  · intro a b
    simp only [convexMatrix, hd.2.1 a b, he.2.1 a b]
  · intro a b hab
    dsimp [convexMatrix]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hweight1) (le_of_lt (hd.2.2.1 a b hab)))
      (mul_pos hweight (he.2.2.1 a b hab))
  · intro a b c
    have h1 := mul_le_mul_of_nonneg_left (hd.2.2.2 a b c) (sub_nonneg.mpr hweight1)
    have h2 := mul_le_mul_of_nonneg_left (he.2.2.2 a b c) (le_of_lt hweight)
    dsimp [convexMatrix]
    linarith

theorem rational_output_convex («λ» : ℚ) :
    convexMatrix (rationalOutput 0) (rationalOutput (1 / 2)) «λ» =
      rationalOutput («λ» / 2) := by
  funext a b
  rcases a with ⟨p, i⟩ | z <;> rcases b with ⟨q, j⟩ | w
  · simp [convexMatrix, rationalOutput] <;> ring
  · dsimp [convexMatrix, rationalOutput]
    split_ifs <;> ring
  · dsimp [convexMatrix, rationalOutput]
    split_ifs <;> ring
  · simp [convexMatrix, rationalOutput] <;> ring

theorem small_perturbations_are_metrics («λ» : ℚ) (hweight : 0 < «λ») (hweight1 : «λ» ≤ 1) :
    MetricMatrix (rationalOutput («λ» / 2)) := by
  rw [← rational_output_convex «λ»]
  exact convex_metric _ _ base_metric half_metric «λ» hweight hweight1

theorem rational_witness_sums (ε : ℚ) :
    rationalOutput ε (Sum.inr 0) (Sum.inr 1) +
      rationalOutput ε (Sum.inl (0, 0)) (Sum.inl (1, 0)) = 9 ∧
    rationalOutput ε (Sum.inr 0) (Sum.inl (0, 0)) +
      rationalOutput ε (Sum.inr 1) (Sum.inl (1, 0)) = 11 + 2 * ε ∧
    rationalOutput ε (Sum.inr 0) (Sum.inl (1, 0)) +
      rationalOutput ε (Sum.inr 1) (Sum.inl (0, 0)) = 11 - 2 * ε := by
  norm_num [rationalOutput, leafPath, corePath, satellitePath, bitPath, pathDistance] <;>
    constructor <;> ring

end SDMGauges
