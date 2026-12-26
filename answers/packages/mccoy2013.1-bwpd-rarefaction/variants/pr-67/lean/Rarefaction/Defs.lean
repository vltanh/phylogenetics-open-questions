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
