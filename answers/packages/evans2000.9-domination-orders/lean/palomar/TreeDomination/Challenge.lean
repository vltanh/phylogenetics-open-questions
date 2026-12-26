module

public import TreeDomination.Defs
public import TreeDomination.CountModel

@[expose] public section

set_option autoImplicit false

namespace TreeDomination

open scoped BigOperators

theorem blackwell_hinge_monotone {A B : Type} [Fintype A] [Fintype B]
    {p : Bool → A → ℝ} {q : Bool → B → ℝ}
    (h : Blackwell p q) (t : ℝ) : hinge q t ≤ hinge p t := by
  sorry

theorem no_hit_moment_bound {A : Type} [Fintype A] (w z : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, 0 ≤ z a) :
    (∑ a, w a * z a ^ 2) ^ 2 ≤ (∑ a, w a * z a) * (∑ a, w a * z a ^ 3) := by
  sorry

theorem short_arm_garbling (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Blackwell (independentArms θ (θ ^ 2)) (independentArms (θ ^ 2) (θ ^ 2)) := by
  sorry

theorem short_arm_path_witness : (1 : ℚ) - (1 / 2) ^ (1 : ℕ) <
    1 - (1 / 2) ^ (2 : ℕ) := by
  sorry

theorem hinge_crossing_formula (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    balancedHinge r - unbalancedHinge r = -(r ^ 2 * (1 - r) ^ 2) / (2 * (1 + r)) ∧
    balancedHinge r < unbalancedHinge r ∧ unbalancedMaximum r < balancedMaximum r := by
  sorry

theorem equal_depth_posterior_kernel :
    Blackwell (fun s a => (uCountRows s a : ℝ)) (fun s b => (vCountRows s b : ℝ)) := by
  sorry

theorem equal_depth_path_witness : noHit 2 ^ 4 < noHit 3 * noHit 1 ^ 5 := by
  sorry

theorem first_posterior_incomparable :
    ¬ Blackwell (fun s a => (pCountRows s a : ℝ)) (fun s b => (qCountRows s b : ℝ)) ∧
    ¬ Blackwell (fun s b => (qCountRows s b : ℝ)) (fun s a => (pCountRows s a : ℝ)) := by
  sorry

end TreeDomination
