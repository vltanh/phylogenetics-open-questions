module

public import TrinetDecomposition.Model

@[expose] public section

namespace TrinetDecomposition

open Finset List Relation

variable {L : Type} [DecidableEq L] {V Shape : Type}

theorem saturation_least_closed (leaves : Finset L) (rule : PairRule L) (seed : Finset L)
    (hseed : seed ⊆ leaves) (hnonempty : seed.Nonempty) :
    let result := iterateRules leaves rule seed leaves.card
    seed ⊆ result ∧ Closed leaves rule result ∧
      ∀ cluster, Closed leaves rule cluster → seed ⊆ cluster → result ⊆ cluster := by
  sorry

theorem pair_closures_enumerate (leaves : Finset L) (rule : PairRule L) (cluster : Finset L)
    (hcluster : Closed leaves rule cluster) (hcard : 2 ≤ cluster.card)
    (hlaminar : ∀ a b, Closed leaves rule a → Closed leaves rule b →
      (a ∩ b).Nonempty → a ⊆ b ∨ b ⊆ a) :
    ∃ x ∈ cluster, ∃ y ∈ cluster, x ≠ y ∧ pairClosure leaves rule x y = cluster := by
  sorry

theorem nested_path_hull (edge : V → V → Prop) (outer inner : V) (large small : Set V)
    (hentry : ReflTransGen edge outer inner) (hselected : small ⊆ large) :
    pathHull (pathHull edge outer large) inner small = pathHull edge inner small := by
  sorry

theorem shortest_trace_recovers (actual observed : List Shape) (candidates : List (List Shape))
    (hactual : actual ∈ candidates) (hobserved : observed ∈ candidates)
    (hsublist : ∀ trace ∈ candidates, actual.Sublist trace)
    (hmin : ∀ trace ∈ candidates, observed.length ≤ trace.length) : observed = actual := by
  sorry

theorem trim_longest_genuine_suffix (upstream downstream chosen : List Shape)
    (candidates : List (List Shape)) (hfull : downstream ∈ candidates)
    (hchosen : chosen ∈ candidates) (hsuffix : ∀ trace ∈ candidates, trace <:+ downstream)
    (hlongest : ∀ trace ∈ candidates, trace.length ≤ chosen.length) :
    stripSuffix (upstream ++ downstream) chosen.length = upstream := by
  sorry

end TrinetDecomposition
