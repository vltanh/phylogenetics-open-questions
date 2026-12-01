import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Rarefaction

open Finset

/-- Uniform mean over the actual fixed-size subsets of the observed individuals. -/
noncomputable def sampleMean {α : Type*} (U : Finset α) (m : ℕ)
    (F : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard m, F S) / (U.card.choose m : ℝ)

/-- Edge-additive score; `A e` lists the individual reads on one side of edge `e`. -/
noncomputable def diversity {α ε : Type*} [DecidableEq α]
    (edges : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (f : ε → ℕ → ℝ) (S : Finset α) : ℝ :=
  ∑ e ∈ edges, length e * f e (S ∩ A e).card

/-- The endpoint convention makes theta zero unrooted phylogenetic diversity. -/
noncomputable def balanceWeight (θ : ℝ) (m k : ℕ) : ℝ :=
  if k = 0 ∨ m ≤ k then 0 else (2 * (min k (m-k) : ℝ) / m) ^ θ

noncomputable def bwpd {α ε : Type*} [DecidableEq α]
    (edges : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (θ : ℝ) (m : ℕ) (S : Finset α) : ℝ :=
  diversity edges A length (fun _ k => balanceWeight θ m k) S

/-- An explicitly evaluable hypergeometric transform. -/
noncomputable def hypergeomMean (N a m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range (m+1), ((a.choose k * (N-a).choose (m-k) : ℕ) : ℝ) * f k) /
    (N.choose m : ℝ)

end Rarefaction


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

namespace RarefactionCovarianceChallenge
open Finset Rarefaction RarefactionCovariance

theorem sum_split_fiber {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m k : ℕ) (hk : k ≤ m) (F : Finset α → ℝ) :
    (∑ S ∈ (U.powersetCard m).filter (fun S => (S ∩ A).card = k), F S) =
      ∑ a ∈ A.powersetCard k, ∑ b ∈ (U \ A).powersetCard (m-k), F (a ∪ b) := by
  sorry

theorem sum_split_samples {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m : ℕ) (F : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard m, F S) =
      ∑ k ∈ range (m+1), ∑ a ∈ A.powersetCard k,
        ∑ b ∈ (U \ A).powersetCard (m-k), F (a ∪ b) := by
  sorry

theorem sampleMean_pair_disjoint {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B)
    (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      disjointMoment U.card A.card B.card m f g := by
  sorry

theorem sampleMean_pair_nested {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hBA : B ⊆ A)
    (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      nestedMoment U.card A.card B.card m f g := by
  sorry

theorem sampleMean_pair {α : Type*} [DecidableEq α]
    (U A B : Finset α) (hA : A ⊆ U) (hB : B ⊆ U)
    (hAB : CompatibleCuts A B) (m : ℕ) (f g : ℕ → ℝ) :
    sampleMean U m (fun S => f (S ∩ A).card * g (S ∩ B).card) =
      pairMoment U A B m f g := by
  sorry

theorem expected_product {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (f g : ε → ℕ → ℝ) :
    sampleMean U m (fun S => diversity edges A length f S * diversity edges A length g S) =
      ∑ e ∈ edges, ∑ d ∈ edges,
        length e * length d * pairMoment U (A e) (A d) m (f e) (g d) := by
  sorry

theorem exact_covariance {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (f g : ε → ℕ → ℝ) :
    sampleCov U m (diversity edges A length f) (diversity edges A length g) =
      covarianceFormula U m edges A length f g := by
  sorry

theorem exact_bwpd_variance {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (hA : ∀ e ∈ edges, A e ⊆ U) (hL : LaminarCuts edges A)
    (length : ε → ℝ) (θ : ℝ) :
    sampleVar U m (bwpd edges A length θ m) =
      covarianceFormula U m edges A length
        (fun _ => balanceWeight θ m) (fun _ => balanceWeight θ m) := by
  sorry

theorem sampleVar_centered {α : Type*} (U : Finset α) (m : ℕ) (hm : m ≤ U.card)
    (F : Finset α → ℝ) :
    sampleVar U m F = sampleMean U m (fun S => (F S - sampleMean U m F)^2) := by
  sorry

theorem rarefaction_chebyshev {α : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (hm : m ≤ U.card) (F : Finset α → ℝ)
    (t : ℝ) (ht : 0 < t) :
    (((U.powersetCard m).filter
        (fun S => t ≤ |F S - sampleMean U m F|)).card : ℝ) /
        (U.card.choose m : ℝ) ≤ sampleVar U m F / t^2 := by
  sorry

end RarefactionCovarianceChallenge
