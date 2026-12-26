import RankedForests.Main

namespace RankedForestsChallenge

open RankedForests

theorem five_polynomials :
    samePoly (rankedPolynomial 5 leftTree leftTree) selfPoly ∧
    samePoly (rankedPolynomial 5 leftTree rightTree) crossPoly ∧
    samePoly (rankedPolynomial 5 rightTree rightTree) selfPoly ∧
    samePoly (rankedPolynomial 5 rightTree leftTree) crossPoly := by
  exact RankedForests.five_polynomials

theorem small_certificates : ∀ n : Fin 5,
    ∀ s ∈ rankings n, ∀ g ∈ rankings n,
      smallCertificate (pdifference (rankedPolynomial n s s) (rankedPolynomial n s g)) := by
  exact RankedForests.small_certificates

theorem certificate_nonneg (p : Poly) (hp : smallCertificate p) (x : ℕ → ℝ)
    (h₀ : 0 ≤ x 0 ∧ x 0 ≤ 1) (h₁ : 0 ≤ x 1 ∧ x 1 ≤ 1) :
    0 ≤ peval p x := by
  exact RankedForests.certificate_nonneg p hp x h₀ h₁

theorem small_dominance (n : ℕ) (hn : n < 5) (s g : Ranking)
    (hs : s ∈ rankings n) (hg : g ∈ rankings n)
    (x : ℕ → ℝ) (hx : ValidParameters n x) :
    probability n s g x ≤ probability n s s x := by
  exact RankedForests.small_dominance n hn s g hs hg x hx

theorem witness_values :
    probability 5 leftTree leftTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 leftTree rightTree witnessParameters =
      941691802563 / 100000000000000 ∧
    probability 5 rightTree rightTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 rightTree leftTree witnessParameters =
      941691802563 / 100000000000000 := by
  exact RankedForests.witness_values

theorem five_wicked : WickedPair 5 leftTree rightTree
    witnessParameters witnessParameters := by
  exact RankedForests.five_wicked

theorem minimum_taxa :
    IsLeast {n : ℕ | ∃ s t x y, WickedPair n s t x y} 5 := by
  exact RankedForests.minimum_taxa

theorem pair_region (x y : ℕ → ℝ)
    (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 leftTree rightTree x y ↔ 0 < margin x ∧ 0 < margin y := by
  exact RankedForests.pair_region x y hx hy

theorem collapsed_margin (z : ℝ) :
    margin (fun e => if e = 2 then z else 1) =
      (z-1)^2 * (2*z^2 + 2*z - 3) / 36 := by
  exact RankedForests.collapsed_margin z

end RankedForestsChallenge
