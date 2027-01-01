module

public import HammingPartitions.Model

/-! Decision rules with a finite observation set and finite action set.
A mixed strategy draws a deterministic rule before seeing the observation. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

variable {Θ X A : Type} [Fintype X] [Fintype A] {n k r : ℕ}

def guarantee (G : Θ → X → A → ℝ) (s : ℝ) : Prop :=
  ∃ d : (X → A) → ℝ, law d ∧
    ∀ θ, s ≤ ∑ g, d g * ∑ x, G θ x (g x)

def parallelGame (M : ℕ) (G : Θ → X → A → ℝ)
    (θ : Fin M → Θ) (x : Fin M → X) (a : Fin M → A) : ℝ :=
  ∏ i, G (θ i) (x i) (a i)

def anchorChange (i : Fin n) (z : Word k r) (x : Alignment n k r) : Alignment n k r :=
  fun j t => Equiv.swap (x i t) (z t) (x j t)

end HammingPartitions
