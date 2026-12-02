import TreeDomination.Defs

namespace TreeDomination

/-- The common stringy-tree comparison in Theorem 1 of the draft. -/
theorem stringy_both {E : Type} [Fintype E] [DecidableEq E]
    (T : Tree E) (hT : IsTree T) (θ : E → ℝ)
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) :
    IsTree (stringy T) ∧ PathDominates (stringy T) T ∧
      Blackwell (channel (stringy T) (copyRates T θ)) (channel T θ) := by
  -- Prune level-n dead ends, then use Pemantle–Peres Thm. 1 and EKPS Thm. 6.1.
  sorry

/-- The posterior hinge comparison uses a full-support uniform prior. -/
theorem blackwell_iff_hinge {A B : Type} [Fintype A] [Fintype B]
    (p : Bool → A → ℝ) (q : Bool → B → ℝ)
    (hp : Stochastic p) (hq : Stochastic q) (hps : SignSymmetric p)
    (hqs : SignSymmetric q) :
    Blackwell p q ↔ ∀ t : ℝ, 0 ≤ t → hinge q t ≤ hinge p t := by
  -- Conditional Jensen, then even piecewise-linear decision payoffs and Blackwell.
  sorry

/-- The pair (2,2) and (1,3) is ordered by every path event. -/
theorem first_path : IsTree P ∧ IsTree Q ∧ PathDominates P Q := by
  -- At level two use Cauchy–Schwarz for the first, second and third moments.
  sorry

/-- The two explicit crossings prevent a kernel in either direction at any interior rate. -/
theorem first_hinge_witnesses (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    let r := θ ^ 2
    let s := 2 * r / (1 + r)
    let v := 4 * r / (1 + r) ^ 2
    hinge (broadcast P θ) s - hinge (broadcast Q θ) s =
      -(r ^ 2 * (1 - r) ^ 2) / (2 * (1 + r)) ∧
    0 < hinge (broadcast P θ) v ∧ hinge (broadcast Q θ) v = 0 := by
  -- Aggregate each child family by unanimous versus split signs.
  sorry

theorem first_incomparable (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ¬ Blackwell (broadcast P θ) (broadcast Q θ) ∧
    ¬ Blackwell (broadcast Q θ) (broadcast P θ) := by
  -- Apply the two strict inequalities in first_hinge_witnesses.
  sorry

/-- A mixed-depth converse that holds for every common edge correlation. -/
theorem mixed_depth_converse :
    IsTree C ∧ IsTree D ∧ ¬ PathDominates C D ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → Blackwell (broadcast C θ) (broadcast D θ) := by
  -- Add a flip to the short arm. Use Bernoulli labels and inspect level two.
  sorry

/-- Both trees have eight leaves, all at depth two. -/
theorem equal_depth_converse :
    IsTree U ∧ IsTree V ∧ ¬ PathDominates U V ∧
    Blackwell (broadcast U (1 / 2)) (broadcast V (1 / 2)) := by
  -- Pemantle–Peres Prop. 6 fails at k=1. Compare hinges at the 14 rational knots.
  sorry

end TreeDomination
