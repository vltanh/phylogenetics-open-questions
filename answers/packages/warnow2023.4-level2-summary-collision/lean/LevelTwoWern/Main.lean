module
public import LevelTwoWern.Sharp
public import LevelTwoWern.Collision
public import LevelTwoWern.Patterns
public import LevelTwoWern.Parallel
public import LevelTwoWern.Factor
public import LevelTwoWern.Support
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

theorem six_leaf_shape (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (g : GirthSix N) (hl : N.leaves.card = 6) (level : ExactLevelTwo N) :
    Nonempty (Frame N) ∧ N.contacts.card = 2 := by
  exact six_frame N v s g hl level

theorem transfer_support (N M : Network) (S : Finset ℕ) (tip : ℕ → ℕ)
    (v : Valid N) (w : Valid M) (sn : S ⊆ N.leaves) (sm : S ⊆ M.leaves)
    (gains : GainSets N ⊆ GainSets M) (few : (Repeated S tip).card ≤ 2)
    (pat : Supports N S tip) : Supports M S tip := by
  exact pat.transfer v w sn sm gains few

end LevelTwoWern
