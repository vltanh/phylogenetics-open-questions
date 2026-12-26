import Rarefaction.Defs

namespace RarefactionCovariance
open Finset Rarefaction

/-- The two-cut response when the counted sides are disjoint. -/
noncomputable def disjointMoment (N a b m : ℕ) (f g : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range (m+1), ∑ j ∈ range (m-k+1),
    (a.choose k : ℝ) * ((b.choose j * (N-a-b).choose (m-k-j) : ℕ) : ℝ) *
      f k * g j) / (N.choose m : ℝ)

/-- The two-cut response when the second counted side lies in the first. -/
noncomputable def nestedMoment (N a b m : ℕ) (f g : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range (m+1), ∑ j ∈ range (k+1),
    ((b.choose j * (a-b).choose (k-j) : ℕ) : ℝ) *
      ((N-a).choose (m-k) : ℝ) * f k * g j) / (N.choose m : ℝ)

/-- The alternatives satisfied by two descendant-side cuts of a rooted tree. -/
def CompatibleCuts {α : Type*} (A B : Finset α) : Prop :=
  Disjoint A B ∨ B ⊆ A ∨ A ⊆ B

/-- A finite laminar cut family is the only tree property needed. -/
def LaminarCuts {α ε : Type*} (edges : Finset ε) (A : ε → Finset α) : Prop :=
  ∀ e ∈ edges, ∀ d ∈ edges, CompatibleCuts (A e) (A d)

/-- At most two bounded loops for a compatible pair. -/
noncomputable def pairMoment {α : Type*} [DecidableEq α]
    (U A B : Finset α) (m : ℕ) (f g : ℕ → ℝ) : ℝ :=
  if Disjoint A B then disjointMoment U.card A.card B.card m f g
  else if B ⊆ A then nestedMoment U.card A.card B.card m f g
  else nestedMoment U.card B.card A.card m g f

/-- Population covariance, conditional on the observed finite read population. -/
noncomputable def sampleCov {α : Type*} (U : Finset α) (m : ℕ)
    (F G : Finset α → ℝ) : ℝ :=
  sampleMean U m (fun S => F S * G S) - sampleMean U m F * sampleMean U m G

/-- Population variance under fixed-depth rarefaction. -/
noncomputable def sampleVar {α : Type*} (U : Finset α) (m : ℕ)
    (F : Finset α → ℝ) : ℝ := sampleCov U m F F

/-- The evaluable edge-pair covariance formula. -/
noncomputable def covarianceFormula {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (length : ε → ℝ) (f g : ε → ℕ → ℝ) : ℝ :=
  ∑ e ∈ edges, ∑ d ∈ edges, length e * length d *
    (pairMoment U (A e) (A d) m (f e) (g d) -
      hypergeomMean U.card (A e).card m (f e) *
      hypergeomMean U.card (A d).card m (g d))

end RarefactionCovariance
