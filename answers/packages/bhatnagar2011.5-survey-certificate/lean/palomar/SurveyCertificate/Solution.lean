import SurveyCertificate.Defs

open scoped Topology

set_option autoImplicit false

namespace SurveyCertificateChallenge

open SurveyCertificate

open Filter
open scoped BigOperators

theorem conditional_pair_information {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    (p : Prior A) (H : Matrix A A ℝ) (α β : ℝ) (hH : compatibleForm p H α β)
    (E : Experiment A U p) (J : Experiment A V p) :
    jointInformation H E J ≤ information H E + information H J +
      combineConstant p.lower α β * information H E * information H J := by
  sorry

theorem chi_pair_information {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    (p : Prior A) (E : Experiment A U p) (J : Experiment A V p) :
    jointChiInformation E J ≤ chiInformation E + chiInformation J +
      chiConstant p.lower * chiInformation E * chiInformation J := by
  sorry

theorem survey_information_bound {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    (p : Prior A) (H : Matrix A A ℝ) (α β : ℝ) (hH : compatibleForm p H α β)
    (E : Experiment A U p) (J : Experiment A V p) (h : isSurvey E J) :
    information H E ≤ information H J := by
  sorry

theorem average_recipe_bound {T Ω : Type} [Fintype T] [Fintype Ω]
    (C : T → ℝ) (B : T → T → ℝ) (mass : T → Ω → ℝ)
    (recipe : T → Ω → Recipe T) (x z : T → ℝ)
    (y : (a : T) → (ω : Ω) → Fin (recipe a ω).children.length → ℝ)
    (hC : ∀ a, 0 ≤ C a) (hmass : ∀ a ω, 0 ≤ mass a ω)
    (hy : ∀ a ω i, 0 ≤ y a ω i ∧
      y a ω i ≤ (recipe a ω).gain i * x ((recipe a ω).children.get i))
    (hlin : ∀ a, (∑ ω : Ω, mass a ω * ∑ i : Fin (recipe a ω).children.length, y a ω i)
      ≤ ∑ b : T, B a b * x b)
    (hstep : ∀ a, z a ≤ ∑ ω : Ω, mass a ω *
      ((∑ i : Fin (recipe a ω).children.length, y a ω i) + overlap (C a) (y a ω))) :
    ∀ a, z a ≤ recipeEnvelope C B mass recipe x a := by
  sorry

theorem contracting_survey_box {T : Type} [Fintype T]
    (P : Polynomial T) (x : ℕ → T → ℝ) (hx : ∀ n a, 0 ≤ x n a)
    (hstep : ∀ n a, x (n + 1) a ≤ envelope P (x n) a)
    (N : ℕ) (t : T → ℝ) (r : ℝ) (hr : 0 ≤ r ∧ r < 1)
    (hentry : ∀ a, x N a ≤ t a) (hbox : ∀ a, envelope P t a ≤ r * t a) :
    (∀ n a, x (N + n) a ≤ r^n * t a) ∧
      ∀ a, Tendsto (fun n => x n a) atTop (𝓝 0) := by
  sorry

theorem contracting_box_from_linear_margin {T : Type} [Fintype T]
    (P : Polynomial T) (w : T → ℝ) (hw : ∀ a, 0 < w a)
    (hmargin : ∀ a, (∑ b : T, P.linear a b * w b) < w a) :
    ∃ (t : T → ℝ) (r : ℝ), (∀ a, 0 < t a) ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ a, envelope P t a ≤ r * t a := by
  sorry

theorem finite_search_entry {T : Type} [Fintype T]
    (x : ℕ → T → ℝ) (surveyBound : ℕ → ℕ → T → ℝ) (t : T → ℝ)
    (ht : ∀ a, 0 < t a)
    (hnr : ∀ a, Tendsto (fun n => x n a) atTop (𝓝 0))
    (hvalid : ∀ n mesh a, x n a ≤ surveyBound n mesh a)
    (hrefine : ∀ n a, Tendsto (fun mesh => surveyBound n mesh a) atTop (𝓝 (x n a))) :
    ∃ n mesh : ℕ, ∀ a, x n a ≤ surveyBound n mesh a ∧ surveyBound n mesh a < t a := by
  sorry

theorem nine_point_depth_four_certificate :
    exampleInfo 4 < 2 / 25 ∧
      examplePolynomial (11/100) < (81/100 : ℝ) * (11/100) := by
  sorry

end SurveyCertificateChallenge
