import TreeDomination.Main

open TreeDomination

namespace TreeDominationChallenge

theorem stringy_both {E : Type} [Fintype E] [DecidableEq E]
    (T : Tree E) (hT : IsTree T) (θ : E → ℝ)
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) :
    IsTree (stringy T) ∧ PathDominates (stringy T) T ∧
      Blackwell (channel (stringy T) (copyRates T θ)) (channel T θ) :=
  TreeDomination.stringy_both T hT θ hθ

theorem blackwell_iff_hinge {A B : Type} [Fintype A] [Fintype B]
    (p : Bool → A → ℝ) (q : Bool → B → ℝ)
    (hp : Stochastic p) (hq : Stochastic q) (hps : SignSymmetric p)
    (hqs : SignSymmetric q) :
    Blackwell p q ↔ ∀ t : ℝ, 0 ≤ t → hinge q t ≤ hinge p t :=
  TreeDomination.blackwell_iff_hinge p q hp hq hps hqs

theorem first_path : IsTree P ∧ IsTree Q ∧ PathDominates P Q :=
  TreeDomination.first_path

theorem first_hinge_witnesses (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    let r := θ ^ 2
    let s := 2 * r / (1 + r)
    let v := 4 * r / (1 + r) ^ 2
    hinge (broadcast P θ) s - hinge (broadcast Q θ) s =
      -(r ^ 2 * (1 - r) ^ 2) / (2 * (1 + r)) ∧
    0 < hinge (broadcast P θ) v ∧ hinge (broadcast Q θ) v = 0 :=
  TreeDomination.first_hinge_witnesses θ hθ₀ hθ₁

theorem first_incomparable (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ¬ Blackwell (broadcast P θ) (broadcast Q θ) ∧
    ¬ Blackwell (broadcast Q θ) (broadcast P θ) :=
  TreeDomination.first_incomparable θ hθ₀ hθ₁

theorem mixed_depth_converse :
    IsTree C ∧ IsTree D ∧ ¬ PathDominates C D ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → Blackwell (broadcast C θ) (broadcast D θ) :=
  TreeDomination.mixed_depth_converse

theorem equal_depth_converse :
    IsTree U ∧ IsTree V ∧ ¬ PathDominates U V ∧
    Blackwell (broadcast U (1 / 2)) (broadcast V (1 / 2)) :=
  TreeDomination.equal_depth_converse

end TreeDominationChallenge
