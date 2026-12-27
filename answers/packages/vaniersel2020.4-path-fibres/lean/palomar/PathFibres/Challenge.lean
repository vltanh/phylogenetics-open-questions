module

public import PathFibres.Defs

public section

namespace PathFibres

open scoped BigOperators

theorem path_core_order {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (taxa : Finset V) (len : ι → ℕ) (paths : ∀ i, Fin (len i + 1) ↪ V)
    (hp : ∀ i, 0 < len i)
    (covers : ∀ v, v ∈ taxa ∨ ∃ i, v ∈ pathInterior (paths i)) :
    Fintype.card V ≤ taxa.card + ∑ i, (len i - 1) := by
  sorry

theorem pendant_path_avoids {V : Type*} (G : SimpleGraph V) (U : Set V) (a : V)
    (hcross : ∀ ⦃u v⦄, G.Adj u v → u ∈ U → v ∉ U → u = a)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ U) (hy : y ∈ U)
    (v : V) (hv : v ∈ p.support) : v ∈ U := by
  sorry

theorem saturated_subgraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (U : Set V) (hn : U.Nonempty) (hg : G.Connected) (hle : H ≤ G)
    (hinside : ∀ ⦃u v⦄, H.Adj u v → u ∈ U → v ∈ U)
    (hdegree : ∀ u ∈ U, H.degree u = G.degree u) :
    U = Set.univ ∧ H = G := by
  sorry

theorem completion_order_bound (n positions core missing r : ℕ)
    (hcore : core ≤ n + positions) (hmissing : missing ≤ positions) (hr : r ≤ 1) :
    core + 5 * missing + 4 * r ≤ n + 6 * positions + 4 := by
  sorry

end PathFibres
