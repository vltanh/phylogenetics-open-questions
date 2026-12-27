import ForwardExponent.Main

set_option autoImplicit false

open ForwardExponent
open scoped BigOperators

namespace ForwardExponentChallenge

theorem tilted_second_moment :
    ((rho * biasedOdds true)^2 + (rho * biasedOdds false)^2) / 2 = 1 := by
  exact ForwardExponent.tilted_second_moment

theorem tilted_positive_drift :
    (49 / 50 : ℝ) * Real.log (7 / 5) + (1 / 50 : ℝ) * Real.log (1 / 5) > 0 := by
  exact ForwardExponent.tilted_positive_drift

theorem square_tilt_is_probability :
    (∑ a : Bool, squareTilt a) = 1 := by
  exact ForwardExponent.square_tilt_is_probability

theorem square_tilt_product {L : ℕ} (f : (Fin L → Bool) → ℝ) :
    nullExpectation squareTilt f =
      nullExpectation nullLetter
        (fun x => (∏ i : Fin L, rho * biasedOdds (x i))^2 * f x) := by
  exact ForwardExponent.square_tilt_product f

theorem likelihood_ratio_tail_upper {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hD : ∀ x, 0 ≤ D x) (s : ℝ) :
    nullExpectation r (thresholdEvent D s) ≤ nullExpectation r D / Real.exp s := by
  exact ForwardExponent.likelihood_ratio_tail_upper r D hr hD s

theorem length_conditioned_tail_upper {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hD : ∀ x, 0 ≤ D x) (hb : 0 < nullExpectation r D)
    (s : ℝ) :
    nullExpectation r (thresholdEvent (oddsAt r true D) s) ≤ 1 / Real.exp s := by
  exact ForwardExponent.length_conditioned_tail_upper r D hr hD hb s

theorem square_tilt_event_lower {L : ℕ} (event : (Fin L → Bool) → ℝ) (s : ℝ)
    (hevent : ∀ x, 0 ≤ event x)
    (hband : ∀ x, 0 < event x → (∏ i : Fin L, rho * biasedOdds (x i)) ≤ Real.exp s) :
    nullExpectation squareTilt event / Real.exp (2 * s) ≤ nullExpectation nullLetter event := by
  exact ForwardExponent.square_tilt_event_lower event s hevent hband

theorem padded_two_specialization {L : ℕ} (x : Fin L → Bool)
    (I : Interval L) (hI : I.1 ≤ I.2) :
    paddedDomainOdds 2 x I = twoDomainOdds x I := by
  exact ForwardExponent.padded_two_specialization x I hI

theorem rawOdds_contains_domain {A : Type} {L : ℕ} (hL : 0 < L) (q : ℝ)
    (hq : hitMode q) (D : (Fin L → A) → Interval L → ℝ) (x : Fin L → A)
    (hD : ∀ J, 0 ≤ D x J) (I : Interval L) (hI : I.1 ≤ I.2) :
    layoutFactor L q * (D x I / (flankLoop L q)^intervalLength I) ≤ rawOdds q D x := by
  exact ForwardExponent.rawOdds_contains_domain hL q hq D x hD I hI

theorem two_length_mass_normalized : HasSum twoLengthMass 1 := by
  exact ForwardExponent.two_length_mass_normalized

theorem tilted_subcritical_moment (β : ℝ) (hβ : 0 < β) (hβ2 : β < 2) :
    ((rho * biasedOdds true)^β + (rho * biasedOdds false)^β) / 2 < 1 := by
  exact ForwardExponent.tilted_subcritical_moment β hβ hβ2

theorem power_likelihood_ratio_tail_upper {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hD : ∀ x, 0 ≤ D x) (s β : ℝ) (hβ : 0 ≤ β) :
    nullExpectation r (thresholdEvent D s) ≤
      nullExpectation r (fun x => (D x)^β) / Real.exp (β * s) := by
  exact ForwardExponent.power_likelihood_ratio_tail_upper r D hr hD s β hβ

end ForwardExponentChallenge
