import Rarefaction.Defs
import Mathlib

namespace Rarefaction
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

noncomputable def balancePower (θ : ℝ) (m r : ℕ) : ℝ :=
  if r = 0 then 0 else Real.rpow (2 * (r : ℝ) / m) θ

/-- Feasible first two counts for a three-cell partition of an m-subset. -/
def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (m + 1)) ×ˢ (range (m + 1))).filter fun p => p.1 + p.2 ≤ m

/-- Exact three-cell transform. The third count is forced by the sample size. -/
noncomputable def threeMean (a b c m : ℕ) (h : ℕ → ℕ → ℝ) : ℝ :=
  (∑ p ∈ triangle m,
      ((Nat.choose a p.1 * Nat.choose b p.2 *
        Nat.choose c (m - p.1 - p.2) : ℕ) : ℝ) * h p.1 p.2) /
    (Nat.choose (a + b + c) m : ℝ)

/-- A rooted-tree input is supplied through its laminar family of descendant sets. -/
def Laminar (E : Finset ι) (side : ι → Finset α) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, side e ⊆ side f ∨ side f ⊆ side e ∨ Disjoint (side e) (side f)

/-- Joint-moment algorithm for nested/disjoint sides, using three-cell tables. -/
noncomputable def jointTable (U : Finset α) (m : ℕ) (A B : Finset α)
    (f g : ℕ → ℝ) : ℝ :=
  if A ⊆ B then
    threeMean A.card (B \ A).card (U \ B).card m (fun i j => f i * g (i + j))
  else if B ⊆ A then
    threeMean B.card (A \ B).card (U \ A).card m (fun i j => g i * f (i + j))
  else
    threeMean A.card B.card (U \ (A ∪ B)).card m (fun i j => f i * g j)

noncomputable def covariance (U : Finset α) (m : ℕ)
    (F G : Finset α → ℝ) : ℝ :=
  sampleMean U m (fun S => F S * G S) - sampleMean U m F * sampleMean U m G

noncomputable def variance (U : Finset α) (m : ℕ) (F : Finset α → ℝ) : ℝ :=
  covariance U m F F

end Rarefaction
