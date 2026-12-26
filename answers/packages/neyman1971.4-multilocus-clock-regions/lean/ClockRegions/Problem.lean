module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {Θ : Type} [PseudoMetricSpace Θ] {X : Type} [Fintype X]
variable {D : ℕ → Type} [∀ n, Fintype (D n)]

structure Model (Θ X : Type) [Fintype X] where
  possible : Θ → Set (X → ℝ)
  attainable : ∀ a, (possible a).Nonempty
  valid : ∀ a p, p ∈ possible a → law p

def pool (M : Model Θ X) (S : Set Θ) : Set (X → ℝ) :=
  {p | ∃ a ∈ S, p ∈ M.possible a}

def shrinking (M : ∀ n, Model Θ (D n)) :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ C : D n → Set Θ,
    (∀ x, ∀ a ∈ C x, ∀ b ∈ C x, dist a b ≤ δ) ∧
    ∀ a, ∀ p ∈ (M n).possible a, eventMass p (fun x => a ∉ C x) ≤ ε

def distinguishable (M : ∀ n, Model Θ (D n)) :=
  ∀ S T : Set Θ, S.Nonempty → T.Nonempty →
    (∃ d : ℝ, 0 < d ∧ ∀ a ∈ S, ∀ b ∈ T, d ≤ dist a b) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ p ∈ closure (convexHull ℝ (pool (M n) S)),
      ∀ q ∈ closure (convexHull ℝ (pool (M n) T)), affinity p q ≤ ε

end ClockRegions
