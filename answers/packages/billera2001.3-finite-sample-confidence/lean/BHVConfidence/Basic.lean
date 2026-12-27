import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace BHVConfidence

/-- Exact margin of one alternative page: inward Euclidean support minus
outward radial support. The coordinates are supplied by the model. -/
def margin (v b : ℝ) : ℝ := v-b

/-- The only positive radial length permitted by a page margin. -/
noncomputable def rayRadius (m : ℝ) : ℝ := max m 0

/-- At most one alternative page is active. -/
def OnePositive {ι : Type*} (d : ι → ℝ) : Prop :=
  ∀ p q, p ≠ q → d p ≤ 0 ∨ d q ≤ 0

/-- Finite-sample deterministic comparison event on every page. -/
def Within {ι : Type*} (d h : ι → ℝ) (eps : ℝ) : Prop :=
  ∀ p, |h p - d p| ≤ eps

/-- Exact product squared radius certificate. -/
noncomputable def radiusSq {ι : Type*} [Fintype ι] (eps : ι → ℝ) : ℝ :=
  4 * ∑ j, (eps j)^2

/-- The unrooted cone is used only after the published/geometrically proved
identification with a product of Euclidean orthant wedges. -/
noncomputable def pageDist (p q : ℕ) (r s : ℝ) : ℝ :=
  if p = q then |r-s| else r+s

end BHVConfidence
