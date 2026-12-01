import TrivialAlignment.PartitionDefs

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

/-- Independent columns, each given its actual finite partition mixture.
The parameters may depend on the column occurrence; shared-parameter models are special
cases of this larger class. -/
def forestLikelihoodFrom {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : ℕ → H → ℝ)
    (component : ℕ → H → Fin (n + 1) → κ) : ℕ → Alignment n α → ℝ
  | _, [] => 1
  | j, c :: A => forestMixture π (weight j) (component j) c *
      forestLikelihoodFrom π weight component (j + 1) A

def forestLikelihood {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : ℕ → H → ℝ)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) : ℝ := forestLikelihoodFrom π weight component 0 A

/-- Columns paired with their occurrence indices, including repeated patterns. -/
def indexedColumns {n : ℕ} {α : Type*} : ℕ → Alignment n α →
    List (ℕ × Column n α)
  | _, [] => []
  | j, c :: A => (j, c) :: indexedColumns (j + 1) A

def BestCommon {n : ℕ} {α : Type*} (π : α → ℝ)
    (input : Fin (n + 1) → List α) (w : List α) : Prop :=
  Common input w ∧ ∀ z, Common input z → wordWeight π z ≤ wordWeight π w

/-- K80 transition probability in terms of its two nontrivial exponential
eigenvalues; the continuous-time interpretation is cited background. -/
def k80Transition (x y : ℝ) : ℝ := 1 / 4 + x / 4 - y / 2

end TrivialAlignment
