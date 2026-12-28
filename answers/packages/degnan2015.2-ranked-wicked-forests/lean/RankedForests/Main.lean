import RankedForests.Defs
import RankedForests.Polynomial

/-! Source-audited draft, not compiled. All finite certificates use the
computable sparse-list representation and kernel `decide`. -/
namespace RankedForests

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The four expressions are generated from lineage partitions, not supplied probabilities. -/
theorem five_polynomials :
    samePoly (rankedPolynomial 5 leftTree leftTree) selfPoly ∧
    samePoly (rankedPolynomial 5 leftTree rightTree) crossPoly ∧
    samePoly (rankedPolynomial 5 rightTree rightTree) selfPoly ∧
    samePoly (rankedPolynomial 5 rightTree leftTree) crossPoly := by
  decide +kernel

/-- All ordered pairs of ranked trees through four taxa, including all labelings. -/
theorem small_certificates : ∀ n : Fin 5,
    ∀ s ∈ rankings n, ∀ g ∈ rankings n,
      smallCertificate (pdifference (rankedPolynomial n s s) (rankedPolynomial n s g)) := by
  decide +kernel

private theorem peval_append (p q : Poly) (x : ℕ → ℝ) :
    peval (p ++ q) x = peval p x + peval q x := by
  simp [peval, List.map_append, List.sum_append]

private theorem peval_scale (c : ℚ) (p : Poly) (x : ℕ → ℝ) :
    peval (pscale c p) x = (c : ℝ) * peval p x := by
  induction p with
  | nil => simp [peval, pscale]
  | cons a p ih =>
      simp only [pscale, List.map_cons, peval, List.sum_cons] at ih ⊢
      simpa [Rat.cast_mul, mul_add, mul_assoc] using congrArg
        (fun z => ((c : ℝ) * (a.2 : ℝ)) * monomial a.1 x + z) ih

private theorem peval_difference (p q : Poly) (x : ℕ → ℝ) :
    peval (pdifference p q) x = peval p x - peval q x := by
  simp [pdifference, peval_append, peval_scale, sub_eq_add_neg]

private theorem basis_eval (x : ℕ → ℝ) (i : Fin 2) (j : Fin 4) :
    peval (smallBasis i j) x =
      (((1 : ℕ).choose i * (3 : ℕ).choose j : ℕ) : ℝ) *
        x 0 ^ (i : ℕ) * (1-x 0) ^ (1-(i : ℕ)) *
        x 1 ^ (j : ℕ) * (1-x 1) ^ (3-(j : ℕ)) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [smallBasis, peval, monomial, List.range_succ]
  all_goals first | exact Or.inl True.intro | (ring <;> simp)

private theorem basis_nonneg (x : ℕ → ℝ)
    (h₀ : 0 ≤ x 0 ∧ x 0 ≤ 1) (h₁ : 0 ≤ x 1 ∧ x 1 ≤ 1)
    (i : Fin 2) (j : Fin 4) : 0 ≤ peval (smallBasis i j) x := by
  rw [basis_eval]
  have hx0 : 0 ≤ x 0 := h₀.1
  have hx1 : 0 ≤ x 1 := h₁.1
  have hx : 0 ≤ 1 - x 0 := sub_nonneg.mpr h₀.2
  have hy : 0 ≤ 1 - x 1 := sub_nonneg.mpr h₁.2
  positivity

/-- Exact coefficient agreement and a nonnegative basis imply real nonnegativity. -/
theorem certificate_nonneg (p : Poly) (hp : smallCertificate p) (x : ℕ → ℝ)
    (h₀ : 0 ≤ x 0 ∧ x 0 ≤ 1) (h₁ : 0 ≤ x 1 ∧ x 1 ≤ 1) :
    0 ≤ peval p x := by
  rcases hp with ⟨heq, hcoeff⟩
  rw [samePoly_sound heq x]
  have hc (i : Fin 2) (j : Fin 4) :
      0 ≤ ((smallCoefficient p i j : ℚ) : ℝ) := by
    exact_mod_cast hcoeff i j
  have h00 := mul_nonneg (hc 0 0) (basis_nonneg x h₀ h₁ 0 0)
  have h01 := mul_nonneg (hc 0 1) (basis_nonneg x h₀ h₁ 0 1)
  have h02 := mul_nonneg (hc 0 2) (basis_nonneg x h₀ h₁ 0 2)
  have h03 := mul_nonneg (hc 0 3) (basis_nonneg x h₀ h₁ 0 3)
  have h10 := mul_nonneg (hc 1 0) (basis_nonneg x h₀ h₁ 1 0)
  have h11 := mul_nonneg (hc 1 1) (basis_nonneg x h₀ h₁ 1 1)
  have h12 := mul_nonneg (hc 1 2) (basis_nonneg x h₀ h₁ 1 2)
  have h13 := mul_nonneg (hc 1 3) (basis_nonneg x h₀ h₁ 1 3)
  simp only [smallExpansion, peval_append, peval_scale]
  exact add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h00 h01)
      h02) h03) h10) h11) h12) h13

/-- The lower bound uses complete finite certificates, not an assumed no-anomaly theorem. -/
theorem small_dominance (n : ℕ) (hn : n < 5) (s g : Ranking)
    (hs : s ∈ rankings n) (hg : g ∈ rankings n)
    (x : ℕ → ℝ) (hx : ValidParameters n x) :
    probability n s g x ≤ probability n s s x := by
  have hp := small_certificates ⟨n, hn⟩ s hs g hg
  have hnonneg := certificate_nonneg _ hp x
    ⟨(hx 0).1.le, (hx 0).2.le⟩ ⟨(hx 1).1.le, (hx 1).2.le⟩
  have hdiff : 0 ≤ probability n s s x - probability n s g x := by
    simpa only [probability, peval_difference] using hnonneg
  linarith

theorem witness_parameters : ValidParameters 5 witnessParameters := by
  intro e
  unfold witnessParameters
  split_ifs <;> norm_num

theorem witness_values :
    probability 5 leftTree leftTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 leftTree rightTree witnessParameters =
      941691802563 / 100000000000000 ∧
    probability 5 rightTree rightTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 rightTree leftTree witnessParameters =
      941691802563 / 100000000000000 := by
  rcases five_polynomials with ⟨h₁, h₂, h₃, h₄⟩
  simp only [probability, samePoly_sound h₁, samePoly_sound h₂,
    samePoly_sound h₃, samePoly_sound h₄]
  norm_num [peval, monomial, selfPoly, crossPoly, m3, witnessParameters]

theorem five_wicked : WickedPair 5 leftTree rightTree
    witnessParameters witnessParameters := by
  rcases witness_values with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨by decide, by decide, by decide,
    witness_parameters, witness_parameters, ?_, ?_⟩
  · rw [h₁, h₂]
    norm_num
  · rw [h₃, h₄]
    norm_num

/-- The minimum number of taxa for a ranked wicked forest is exactly five. -/
theorem minimum_taxa :
    IsLeast {n : ℕ | ∃ s t x y, WickedPair n s t x y} 5 := by
  refine ⟨⟨leftTree, rightTree, witnessParameters, witnessParameters, five_wicked⟩, ?_⟩
  intro n h
  rcases h with ⟨s, t, x, y, hs, ht, hst, hx, hy, hstx, htsy⟩
  by_contra hn
  have hsmall : n < 5 := by omega
  have hdom := small_dominance n hsmall s t hs ht x hx
  exact (not_lt_of_ge hdom) hstx

/-- The complete parameter criterion for this reciprocal pair. -/
theorem pair_region (x y : ℕ → ℝ)
    (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 leftTree rightTree x y ↔ 0 < margin x ∧ 0 < margin y := by
  rcases five_polynomials with ⟨h₁, h₂, h₃, h₄⟩
  have hxgap : probability 5 leftTree rightTree x -
      probability 5 leftTree leftTree x = margin x := by
    simp only [probability, margin, samePoly_sound h₁, samePoly_sound h₂]
  have hygap : probability 5 rightTree leftTree y -
      probability 5 rightTree rightTree y = margin y := by
    simp only [probability, margin, samePoly_sound h₃, samePoly_sound h₄]
  constructor
  · rintro ⟨_, _, _, _, _, ha, hb⟩
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    refine ⟨by decide, by decide, by decide, hx, hy, ?_, ?_⟩ <;> linarith

/-- Boundary factorization explaining the nonempty positive-length region. -/
theorem collapsed_margin (z : ℝ) :
    margin (fun e => if e = 2 then z else 1) =
      (z-1)^2 * (2*z^2 + 2*z - 3) / 36 := by
  norm_num [margin, peval, monomial, selfPoly, crossPoly, m3]
  ring

end RankedForests
