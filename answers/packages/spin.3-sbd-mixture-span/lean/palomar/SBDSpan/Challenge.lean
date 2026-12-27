import Mathlib

/-! Independent Palomar challenge. Intentional holes occur only in its targets. -/
noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace SBDSpan

abbrev Tensor (ι κ : Type*) := (ι → κ) → ℝ

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def mass (p : Tensor ι κ) : ℝ := ∑ x, p x

def marginal (p : Tensor ι κ) (i : ι) (a : κ) : ℝ :=
  ∑ x, if x i = a then p x else 0

def productLaw (v : ι → κ → ℝ) : Tensor ι κ := fun x => ∏ i, v i (x i)

def base (π : κ → ℝ) : Tensor ι κ := productLaw (fun _ => π)

def centeredMonomial (π : κ → ℝ) (v : ι → κ → ℝ) (S : Finset ι) : Tensor ι κ :=
  fun y => ∏ i, if i ∈ S then v i (y i) else π (y i)

def centeredInteraction (π : κ → ℝ) (p : Tensor ι κ) (S : Finset ι) : Tensor ι κ :=
  fun y => ∑ x, p x * centeredMonomial π (fun i a => (if x i = a then 1 else 0) - π a) S y

def star (π : κ → ℝ) (M : ι → κ → κ → ℝ) : Tensor ι κ :=
  fun x => ∑ r, π r * ∏ i, M i r (x i)

def PositiveStationary (π : κ → ℝ) (M : ι → κ → κ → ℝ) : Prop :=
  (∀ i r a, 0 < M i r a) ∧
  (∀ i r, ∑ a, M i r a = 1) ∧
  (∀ i a, ∑ r, π r * M i r a = π a)

def starSet (π : κ → ℝ) : Set (Tensor ι κ) :=
  {p | ∃ M, PositiveStationary π M ∧ p = star π M}

def starSpan (π : κ → ℝ) : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (starSet π)

def CommonMarginals (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∀ i a, marginal p i a = mass p * π a

def moment (π u : κ → ℝ) (j : ℕ) : ℝ := ∑ r, π r * u r ^ j

def perturb (π u : κ → ℝ) (v : ι → κ → ℝ) (ε : ℝ) (S : Finset ι)
    (i : ι) (r a : κ) : ℝ :=
  π a + if i ∈ S then ε * u r * v i a else 0

def radius (π : κ → ℝ) : ℝ := (∏ a, π a) / 2

def rootContrast (π : κ → ℝ) (a : κ) (r : κ) : ℝ :=
  (if r = a then 1 else 0) - π a

def SignedStarMixture (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ starSet π) ∧ (∑ q ∈ t, c q) = 1 ∧
    (∑ q ∈ t, c q • q) = p

def uniformBinary (_ : Bool) : ℝ := 1 / ((2 : ℕ) : ℝ)

def flipPattern (x : ι → Bool) : ι → Bool := fun i => !(x i)

def FlipInvariant (p : Tensor ι Bool) : Prop := ∀ x, p (flipPattern x) = p x

def AcrossMarginals (p : Tensor ι κ) : Prop :=
  ∀ i j a, marginal p i a = marginal p j a

def variableStarSet : Set (Tensor ι κ) :=
  {p | ∃ π : κ → ℝ, (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧ p ∈ starSet π}

def variableStarSpan : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (variableStarSet (ι := ι) (κ := κ))

def SignedVariableMixture (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ variableStarSet) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

def nonsingularStarSet (π : κ → ℝ) : Set (Tensor ι κ) :=
  {p | ∃ M : ι → Matrix κ κ ℝ,
    PositiveStationary π M ∧ (∀ i, (M i).det ≠ 0) ∧ p = star π M}

def nonsingularStarSpan (π : κ → ℝ) : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (nonsingularStarSet π)

def SignedNonsingularStarMixture (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ nonsingularStarSet π) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

def nonsingularVariableStarSet : Set (Tensor ι κ) :=
  {p | ∃ π : κ → ℝ, (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧
    p ∈ nonsingularStarSet π}

def nonsingularVariableStarSpan : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (nonsingularVariableStarSet (ι := ι) (κ := κ))

def SignedNonsingularVariableMixture (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ nonsingularVariableStarSet) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

end SBDSpan
-- END SHARED DEFINITIONS

namespace SBDSpanChallenge
open SBDSpan
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Theorem 1, linear span. -/
theorem mem_starSpan_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    p ∈ starSpan π ↔ CommonMarginals π p := by
  sorry

/-- Theorem 1, affine span. -/
theorem signedStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  sorry

/-- Theorem 1, at least three states. -/
theorem largeAlphabet_signedStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) (p : Tensor ι κ) :
    SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  sorry

/-- Theorem 1, complete linear rules. -/
theorem linear_rule_complete (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ starSet π, L p = 0) ↔ (∀ p, CommonMarginals π p → L p = 0) := by
  sorry

/-- Theorem 1, nonuniform binary (known case). -/
theorem binary_nonuniform_signedStarMixture_iff (π : Bool → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) (hne : π false ≠ 1 / 2)
    (p : Tensor ι Bool) : SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  sorry

/-- Lemma 2, unconditional expansion. -/
theorem tensor_centered_expansion (π : κ → ℝ) (p : Tensor ι κ) :
    p = ∑ S : Finset ι, centeredInteraction π p S := by
  sorry

/-- Lemma 2, empty interaction. -/
theorem centeredInteraction_empty (π : κ → ℝ) (p : Tensor ι κ) :
    centeredInteraction π p ∅ = mass p • base π := by
  sorry

/-- Lemma 2, singleton interaction. -/
theorem centeredInteraction_singleton (π : κ → ℝ) (p : Tensor ι κ)
    (i : ι) (y : ι → κ) :
    centeredInteraction π p {i} y =
      (marginal p i (y i) - mass p * π (y i)) *
        ∏ j ∈ ({i} : Finset ι)ᶜ, π (y j) := by
  sorry

/-- Lemma 2, deletion of singleton terms. -/
theorem commonMarginals_decomposition (π : κ → ℝ) (p : Tensor ι κ)
    (hp : CommonMarginals π p) :
    p = mass p • base π +
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card),
        centeredInteraction π p S := by
  sorry

/-- Lemma 3, positive stationary witnesses. -/
theorem perturb_good (π u : κ → ℝ) (v : ι → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hu : ∑ r, π r * u r = 0) (hv : ∀ i, ∑ a, v i a = 0)
    (hub : ∀ r, |u r| ≤ 1) (hvb : ∀ i a, |v i a| ≤ 1) (S : Finset ι) :
    PositiveStationary π (perturb π u v (radius π) S) := by
  sorry

/-- Lemma 3, finite-difference identity. -/
theorem finite_difference (π u : κ → ℝ) (v : ι → κ → ℝ) (ε : ℝ) (S : Finset ι) :
    (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card •
      star π (perturb π u v ε (S \ D))) =
    (ε ^ S.card * moment π u S.card) • centeredMonomial π v S := by
  sorry

/-- Lemma 3, generated interaction. -/
theorem monomial_mem_of_moment (π u : κ → ℝ) (v : ι → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hu : ∑ r, π r * u r = 0) (hv : ∀ i, ∑ a, v i a = 0)
    (hub : ∀ r, |u r| ≤ 1) (hvb : ∀ i a, |v i a| ≤ 1)
    (S : Finset ι) (hm : moment π u S.card ≠ 0) :
    centeredMonomial π v S ∈ starSpan π := by
  sorry

/-- Lemma 4, centered contrast. -/
theorem rootContrast_mean (π : κ → ℝ) (hs : ∑ r, π r = 1) (a : κ) :
    ∑ r, π r * rootContrast π a r = 0 := by
  sorry

/-- Lemma 4, bounded contrast. -/
theorem rootContrast_abs (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a r : κ) : |rootContrast π a r| ≤ 1 := by
  sorry

/-- Lemma 4, exact moment. -/
theorem rootContrast_moment (π : κ → ℝ) (hs : ∑ r, π r = 1) (a : κ) (j : ℕ) :
    moment π (rootContrast π a) j =
      π a * (1 - π a) ^ j + (1 - π a) * (-π a) ^ j := by
  sorry

/-- Lemma 4, every order at least two. -/
theorem rootContrast_moment_pos (π : κ → ℝ) (hs : ∑ r, π r = 1)
    (a : κ) (ha0 : 0 < π a) (ha : π a < 1 / 2) (j : ℕ) (hj : 2 ≤ j) :
    0 < moment π (rootContrast π a) j := by
  sorry

/-- Theorem 5, uniform binary linear span (known case). -/
theorem binary_mem_starSpan_iff (p : Tensor ι Bool) :
    p ∈ starSpan uniformBinary ↔ FlipInvariant p := by
  sorry

/-- Theorem 5, uniform binary affine span (known case). -/
theorem binary_signedStarMixture_iff (p : Tensor ι Bool) :
    SignedStarMixture uniformBinary p ↔ mass p = 1 ∧ FlipInvariant p := by
  sorry

/-- Theorem 6, variable composition linear span. -/
theorem mem_variableSpan_iff [Nonempty ι] [Nontrivial κ] (p : Tensor ι κ) :
    p ∈ variableStarSpan ↔ AcrossMarginals p := by
  sorry

/-- Theorem 6, variable composition affine span. -/
theorem signedVariableMixture_iff [Nonempty ι] [Nontrivial κ] (p : Tensor ι κ) :
    SignedVariableMixture p ↔ mass p = 1 ∧ AcrossMarginals p := by
  sorry

/-- Lemma 12, fixed-composition nonsingular span. -/
theorem nonsingularStarSpan_eq (π : κ → ℝ) :
    nonsingularStarSpan (ι := ι) π = starSpan π := by
  sorry

/-- Lemma 12, nonsingular affine hull. -/
theorem signedNonsingularStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    SignedNonsingularStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  sorry

/-- Lemma 12, nonsingular known binary exception. -/
theorem binary_signedNonsingularStarMixture_iff (p : Tensor ι Bool) :
    SignedNonsingularStarMixture uniformBinary p ↔ mass p = 1 ∧ FlipInvariant p := by
  sorry

/-- Lemma 12, variable-composition nonsingular span. -/
theorem nonsingularVariableStarSpan_eq :
    nonsingularVariableStarSpan (ι := ι) (κ := κ) = variableStarSpan := by
  sorry

/-- Lemma 12, variable-composition nonsingular affine hull. -/
theorem signedNonsingularVariableMixture_iff [Nonempty ι] [Nontrivial κ]
    (p : Tensor ι κ) :
    SignedNonsingularVariableMixture p ↔ mass p = 1 ∧ AcrossMarginals p := by
  sorry

end SBDSpanChallenge
