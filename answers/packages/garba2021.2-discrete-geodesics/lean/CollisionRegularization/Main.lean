import CollisionRegularization.LeafModel
import CollisionRegularization.Paths

namespace CollisionRegularization

theorem three_pieces_preserve_model (n : ℕ) (s : ℝ) (hs : Angle s)
    (C : Set (Character n → ℝ)) (γ : ℝ → Character n → ℝ)
    (hγ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → LeafModel n C (γ t))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    LeafModel n C (leftBridge n s (γ 0) t) ∧
    LeafModel n C (middlePath n s γ t) ∧
    LeafModel n C (rightBridge n s (γ 1) t) := by
  refine ⟨?_, ?_, ?_⟩
  · exact regularize_preserves_leafModel n (s * t) (angle_mul_unit s t hs ht0 ht1)
      C (γ 0) (hγ 0 le_rfl zero_le_one)
  · exact regularize_preserves_leafModel n s hs C (γ t) (hγ t ht0 ht1)
  · exact regularize_preserves_leafModel n (s * (1 - t))
      (angle_mul_unit s (1 - t) hs (by linarith) (by linarith))
      C (γ 1) (hγ 1 zero_le_one le_rfl)

end CollisionRegularization
