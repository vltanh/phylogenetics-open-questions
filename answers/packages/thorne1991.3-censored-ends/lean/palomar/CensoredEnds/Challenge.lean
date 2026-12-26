module

public import CensoredEnds.Defs

public section

namespace CensoredEnds

open scoped BigOperators Topology Matrix.Norms.Operator
open Filter

theorem observation_normalization {U V X Y : Type}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (p : U × V → ℝ) (left : U → X → ℝ) (right : V → Y → ℝ)
    (hp : ∑ uv, p uv = 1) (hl : ∀ u, ∑ x, left u x = 1) (hr : ∀ v, ∑ y, right v y = 1) :
    ∑ z, observedMass p left right z = 1 := by
  sorry

theorem row_tails_imply_matrix_tails {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrows : ∀ i, Tendsto (fun k : ℕ => ∑ j, (Q ^ k) i j) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => Q ^ k) atTop (𝓝 0) := by
  sorry

theorem silent_closure {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (htail : Tendsto (fun k : ℕ => Q ^ k) atTop (𝓝 0)) :
    ∃ C : Matrix S S ℝ, (1 - Q) * C = 1 ∧ C * (1 - Q) = 1 ∧
      ∀ i j, HasSum (fun k : ℕ => (Q ^ k) i j) (C i j) := by
  sorry

theorem prefix_likelihood_unique {S T : Type} [Fintype S] [DecidableEq S]
    (Q C : Matrix S S ℝ) (B X : Matrix S T ℝ)
    (hleft : (1 - Q) * C = 1) (hright : C * (1 - Q) = 1) :
    X = Q * X + B ↔ X = C * B := by
  sorry

end CensoredEnds
