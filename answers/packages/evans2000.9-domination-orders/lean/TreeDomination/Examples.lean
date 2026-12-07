module

public import TreeDomination.Hinge

@[expose] public section

namespace TreeDomination

open scoped BigOperators

/-- Applying one extra edge to the shorter independent arm gives the equal-length experiment. -/
theorem short_arm_garbling (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Blackwell (independentArms θ (θ ^ 2)) (independentArms (θ ^ 2) (θ ^ 2)) := by
  let K (a b : Bool × Bool) := if a.2 = b.2 then binarySymmetric θ a.1 b.1 else 0
  refine ⟨K,?_,?_,?_⟩
  · intro a b
    change 0 ≤ if a.2 = b.2 then binarySymmetric θ a.1 b.1 else 0
    have hp : 0 ≤ (1 + θ) / 2 := by linarith
    have hm : 0 ≤ (1 - θ) / 2 := by linarith
    unfold binarySymmetric
    split
    · split
      · exact hp
      · exact hm
    · exact le_rfl
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> simp [K,binarySymmetric,Fintype.sum_prod_type] <;> ring
  · rintro s ⟨a,b⟩
    cases s <;> cases a <;> cases b <;>
      simp [K,independentArms,binarySymmetric,Fintype.sum_prod_type] <;> ring

/-- The height-two independent-arm hit probabilities for the fair-bit path event. -/
theorem short_arm_path_witness : (1 : ℚ) - (1 / 2) ^ (1 : ℕ) <
    1 - (1 / 2) ^ (2 : ℕ) := by
  norm_num

/-- The closed hinge expressions and posterior maxima cross at every interior rate. -/
theorem hinge_crossing_formula (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    balancedHinge r - unbalancedHinge r = -(r ^ 2 * (1 - r) ^ 2) / (2 * (1 + r)) ∧
    balancedHinge r < unbalancedHinge r ∧ unbalancedMaximum r < balancedMaximum r := by
  have h₁ : 0 < 1 + r := by linarith
  have h₂ : 0 < 1 + 2 * r + 5 * r ^ 2 := by positivity
  have hd : balancedHinge r - unbalancedHinge r =
      -(r ^ 2 * (1 - r) ^ 2) / (2 * (1 + r)) := by
    unfold balancedHinge unbalancedHinge
    field_simp
    ring
  refine ⟨hd,?_ ,?_⟩
  · apply sub_neg.mp
    rw [hd]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  · have h : balancedMaximum r - unbalancedMaximum r =
        4 * r ^ 2 * (1 - r) ^ 2 / ((1 + r) ^ 2 * (1 + 2 * r + 5 * r ^ 2)) := by
      unfold balancedMaximum unbalancedMaximum
      field_simp
      ring
    apply sub_pos.mp
    rw [h]
    positivity

end TreeDomination
