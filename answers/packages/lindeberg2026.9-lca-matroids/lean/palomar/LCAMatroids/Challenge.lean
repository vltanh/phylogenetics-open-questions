module
public import LCAMatroids.Model
public section

namespace LCAMatroidsDraft
open Finset

variable {X V W : Type*} [DecidableEq X] [PartialOrder V] [PartialOrder W]

theorem same_closure_realizes_in_ground_view
    (G : View X V) (H : View X W) (ground sub : Finset (Arc X))
    (hground : Realizes G ground) (hsub : sub ⊆ ground)
    (hsame : SameClosure ground sub) (hreal : Realizes H sub) :
    Realizes G sub := by
  sorry

theorem partition_basis_exchange (ground a b : Finset (Arc X))
    (ha : PartitionBasis ground a) (hb : PartitionBasis ground b) (e : Arc X)
    (he : e ∈ a \ b) :
    ∃ f ∈ b \ a, PartitionBasis ground (insert f (a.erase e)) := by
  sorry

theorem arbitrary_size_positive_networks [Fintype X] (hn : 3 ≤ Fintype.card X) :
    ∃ G : View X (PairVertex X),
      (∃ root : PairVertex X, ∀ v, v ≤ root) ∧
      PairIncomparable G ∧ ∀ p : Label X, ∃ v, G.lca p = some v := by
  sorry

end LCAMatroidsDraft
