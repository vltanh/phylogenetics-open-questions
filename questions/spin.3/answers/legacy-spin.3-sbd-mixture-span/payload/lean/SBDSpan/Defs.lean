import Mathlib

/-! Canonical definitions: no theorem conclusions are included in model hypotheses. -/
noncomputable section
open scoped BigOperators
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

end SBDSpan
