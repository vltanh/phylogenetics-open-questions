import ForwardExponent.Defs

set_option autoImplicit false

namespace ForwardExponentChallenge

open ForwardExponent

open scoped BigOperators
open Filter

theorem tilted_second_moment :
    ((rho * biasedOdds true)^2 + (rho * biasedOdds false)^2) / 2 = 1 := by
  sorry

theorem padded_two_specialization {L : ℕ} (x : Fin L → Bool)
    (I : Interval L) (hI : I.1 ≤ I.2) :
    paddedDomainOdds 2 x I = twoDomainOdds x I := by
  sorry

theorem uniform_subcritical_moments
    (q β C : ℝ) (hq : hitMode q) (hβ : 1 ≤ β ∧ β < 2)
    (N : ℕ → ℕ) (hN : ∀ᶠ L in atTop, 2 ≤ N L ∧ (N L : ℝ) ≤ C * L) :
    ∃ M : ℝ, ∀ᶠ L in atTop,
      nullExpectation nullLetter
        (fun x : Fin L → Bool => Real.rpow (rawOdds q (paddedDomainOdds (N L)) x) β)
      ≤ M := by
  sorry

theorem two_match_tail_slope
    (q : ℝ) (hq : hitMode q) (conditioned : Bool) (s : ℕ → ℝ)
    (hs : Tendsto s atTop atTop)
    (hlog : Tendsto (fun L => Real.log (L : ℝ) / s L) atTop (𝓝 0))
    (hsub : Tendsto (fun L => s L / (L : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun L => logTail nullLetter
      (oddsAt nullLetter conditioned (rawOdds (L := L) q twoDomainOdds)) (s L))
      atTop (𝓝 2) := by
  sorry

theorem padded_tail_slope
    (q : ℝ) (hq : hitMode q) (conditioned : Bool) (N : ℕ → ℕ) (C : ℝ)
    (hN : ∀ᶠ L in atTop, 2 ≤ N L ∧ (N L : ℝ) ≤ C * L)
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hlog : Tendsto (fun L => Real.log (L : ℝ) / s L) atTop (𝓝 0))
    (hsub : Tendsto (fun L => s L / (L : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun L => logTail nullLetter
      (oddsAt nullLetter conditioned (rawOdds (L := L) q (paddedDomainOdds (N L)))) (s L))
      atTop (𝓝 2) := by
  sorry

theorem ungapped_tail_slope
    {A : Type} [Fintype A] [Inhabited A] (r : A → ℝ)
    (hr : ∀ a, 0 < r a) (hrsum : ∑ a : A, r a = 1)
    (N : ℕ → ℕ) (Q : (L : ℕ) → Fin (N L) → A → ℝ)
    (hQ : ∀ L i a, 0 ≤ Q L i a) (hQsum : ∀ L i, ∑ a : A, Q L i a = 1)
    (q : ℝ) (hq : hitMode q) (conditioned : Bool)
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hlog : Tendsto (fun L => Real.log ((N L : ℝ) * L) / s L) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η)
    (hinfo : ∀ᶠ L in atTop, ∃ J : Interval (N L),
      J.1 ≤ J.2 ∧ intervalLength J ≤ L ∧
        (1 + η) * s L ≤ ∑ i ∈ intervalPositions J, entropy r (Q L i)) :
    Tendsto (fun L => logTail r
      (oddsAt r conditioned (rawOdds (L := L) q (ungappedDomainOdds r (Q L)))) (s L))
      atTop (𝓝 1) := by
  sorry

end ForwardExponentChallenge
