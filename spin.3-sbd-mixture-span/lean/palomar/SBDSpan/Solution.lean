import SBDSpan.Nonsingular

/-! Matching solutions; no import of the Challenge. Source-reviewed and uncompiled. -/
noncomputable section
open scoped BigOperators

namespace SBDSpanChallenge
open SBDSpan
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Theorem 1, linear span. -/
theorem mem_starSpan_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    p ∈ starSpan π ↔ CommonMarginals π p := by
  exact SBDSpan.mem_starSpan_iff π hπ hs a ha p

/-- Theorem 1, affine span. -/
theorem signedStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  exact SBDSpan.signedStarMixture_iff π hπ hs a ha p

/-- Theorem 1, at least three states. -/
theorem largeAlphabet_signedStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) (p : Tensor ι κ) :
    SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  exact SBDSpan.largeAlphabet_signedStarMixture_iff π hπ hs hk p

/-- Theorem 1, complete linear rules. -/
theorem linear_rule_complete (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ starSet π, L p = 0) ↔ (∀ p, CommonMarginals π p → L p = 0) := by
  exact SBDSpan.linear_rule_complete π hπ hs a ha L

/-- Theorem 1, nonuniform binary (known case). -/
theorem binary_nonuniform_signedStarMixture_iff (π : Bool → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) (hne : π false ≠ 1 / 2)
    (p : Tensor ι Bool) : SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  exact SBDSpan.binary_nonuniform_signedStarMixture_iff π hπ hs hne p

/-- Lemma 2, unconditional expansion. -/
theorem tensor_centered_expansion (π : κ → ℝ) (p : Tensor ι κ) :
    p = ∑ S : Finset ι, centeredInteraction π p S := by
  exact SBDSpan.tensor_centered_expansion π p

/-- Lemma 2, empty interaction. -/
theorem centeredInteraction_empty (π : κ → ℝ) (p : Tensor ι κ) :
    centeredInteraction π p ∅ = mass p • base π := by
  exact SBDSpan.centeredInteraction_empty π p

/-- Lemma 2, singleton interaction. -/
theorem centeredInteraction_singleton (π : κ → ℝ) (p : Tensor ι κ)
    (i : ι) (y : ι → κ) :
    centeredInteraction π p {i} y =
      (marginal p i (y i) - mass p * π (y i)) *
        ∏ j ∈ ({i} : Finset ι)ᶜ, π (y j) := by
  exact SBDSpan.centeredInteraction_singleton π p i y

/-- Lemma 2, deletion of singleton terms. -/
theorem commonMarginals_decomposition (π : κ → ℝ) (p : Tensor ι κ)
    (hp : CommonMarginals π p) :
    p = mass p • base π +
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card),
        centeredInteraction π p S := by
  exact SBDSpan.commonMarginals_decomposition π p hp

/-- Lemma 3, positive stationary witnesses. -/
theorem perturb_good (π u : κ → ℝ) (v : ι → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hu : ∑ r, π r * u r = 0) (hv : ∀ i, ∑ a, v i a = 0)
    (hub : ∀ r, |u r| ≤ 1) (hvb : ∀ i a, |v i a| ≤ 1) (S : Finset ι) :
    PositiveStationary π (perturb π u v (radius π) S) := by
  exact SBDSpan.perturb_good π u v hπ hs hu hv hub hvb S

/-- Lemma 3, finite-difference identity. -/
theorem finite_difference (π u : κ → ℝ) (v : ι → κ → ℝ) (ε : ℝ) (S : Finset ι) :
    (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card •
      star π (perturb π u v ε (S \ D))) =
    (ε ^ S.card * moment π u S.card) • centeredMonomial π v S := by
  exact SBDSpan.finite_difference π u v ε S

/-- Lemma 3, generated interaction. -/
theorem monomial_mem_of_moment (π u : κ → ℝ) (v : ι → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hu : ∑ r, π r * u r = 0) (hv : ∀ i, ∑ a, v i a = 0)
    (hub : ∀ r, |u r| ≤ 1) (hvb : ∀ i a, |v i a| ≤ 1)
    (S : Finset ι) (hm : moment π u S.card ≠ 0) :
    centeredMonomial π v S ∈ starSpan π := by
  exact SBDSpan.monomial_mem_of_moment π u v hπ hs hu hv hub hvb S hm

/-- Lemma 4, centered contrast. -/
theorem rootContrast_mean (π : κ → ℝ) (hs : ∑ r, π r = 1) (a : κ) :
    ∑ r, π r * rootContrast π a r = 0 := by
  exact SBDSpan.rootContrast_mean π hs a

/-- Lemma 4, bounded contrast. -/
theorem rootContrast_abs (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a r : κ) : |rootContrast π a r| ≤ 1 := by
  exact SBDSpan.rootContrast_abs π hπ hs a r

/-- Lemma 4, exact moment. -/
theorem rootContrast_moment (π : κ → ℝ) (hs : ∑ r, π r = 1) (a : κ) (j : ℕ) :
    moment π (rootContrast π a) j =
      π a * (1 - π a) ^ j + (1 - π a) * (-π a) ^ j := by
  exact SBDSpan.rootContrast_moment π hs a j

/-- Lemma 4, every order at least two. -/
theorem rootContrast_moment_pos (π : κ → ℝ) (hs : ∑ r, π r = 1)
    (a : κ) (ha0 : 0 < π a) (ha : π a < 1 / 2) (j : ℕ) (hj : 2 ≤ j) :
    0 < moment π (rootContrast π a) j := by
  exact SBDSpan.rootContrast_moment_pos π hs a ha0 ha j hj

/-- Theorem 5, uniform binary linear span (known case). -/
theorem binary_mem_starSpan_iff (p : Tensor ι Bool) :
    p ∈ starSpan uniformBinary ↔ FlipInvariant p := by
  exact SBDSpan.binary_mem_starSpan_iff p

/-- Theorem 5, uniform binary affine span (known case). -/
theorem binary_signedStarMixture_iff (p : Tensor ι Bool) :
    SignedStarMixture uniformBinary p ↔ mass p = 1 ∧ FlipInvariant p := by
  exact SBDSpan.binary_signedStarMixture_iff p

/-- Theorem 6, variable composition linear span. -/
theorem mem_variableSpan_iff [Nonempty ι] [Nontrivial κ] (p : Tensor ι κ) :
    p ∈ variableStarSpan ↔ AcrossMarginals p := by
  exact SBDSpan.mem_variableSpan_iff p

/-- Theorem 6, variable composition affine span. -/
theorem signedVariableMixture_iff [Nonempty ι] [Nontrivial κ] (p : Tensor ι κ) :
    SignedVariableMixture p ↔ mass p = 1 ∧ AcrossMarginals p := by
  exact SBDSpan.signedVariableMixture_iff p

/-- Lemma 12, fixed-composition nonsingular span. -/
theorem nonsingularStarSpan_eq (π : κ → ℝ) :
    nonsingularStarSpan (ι := ι) π = starSpan π := by
  exact SBDSpan.nonsingularStarSpan_eq π

/-- Lemma 12, nonsingular affine hull. -/
theorem signedNonsingularStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    SignedNonsingularStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  exact SBDSpan.signedNonsingularStarMixture_iff π hπ hs a ha p

/-- Lemma 12, nonsingular known binary exception. -/
theorem binary_signedNonsingularStarMixture_iff (p : Tensor ι Bool) :
    SignedNonsingularStarMixture uniformBinary p ↔ mass p = 1 ∧ FlipInvariant p := by
  exact SBDSpan.binary_signedNonsingularStarMixture_iff p

/-- Lemma 12, variable-composition nonsingular span. -/
theorem nonsingularVariableStarSpan_eq :
    nonsingularVariableStarSpan (ι := ι) (κ := κ) = variableStarSpan := by
  exact SBDSpan.nonsingularVariableStarSpan_eq

/-- Lemma 12, variable-composition nonsingular affine hull. -/
theorem signedNonsingularVariableMixture_iff [Nonempty ι] [Nontrivial κ]
    (p : Tensor ι κ) :
    SignedNonsingularVariableMixture p ↔ mass p = 1 ∧ AcrossMarginals p := by
  exact SBDSpan.signedNonsingularVariableMixture_iff p

end SBDSpanChallenge
