module
public import LCSThreshold.Diagonal
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical


def drift (n steps : ℕ) (r K : ℝ) : Prop :=
  ∃ Y : ℕ → WordPair n → ℝ, (∀ p, 0 ≤ Y 0 p) ∧
  (∀ k < steps, ∃ e : WordPair n ≃ WordPair n,
    ∀ p, 2 * (Y k p + r) ≤ Y (k+1) p + Y (k+1) (e p)) ∧
  (∀ p, Y steps p ≤ diagonal p + K)

end LCSThreshold
