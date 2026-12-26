import BridgeOrientation.Defs

open scoped BigOperators

namespace BridgeOrientation

variable {V I E : Type*} {m k : ℕ}

/-- A bridge component has zero incoming bridges if it contains the root, and one otherwise. -/
theorem local_reticulation_budget [Fintype V] [DecidableEq V]
    (D : RootedOrientation V) (B : Finset V) (hbinary : IsBinary D)
    (hentry : enteringArcCount D B + (if D.root ∈ B then 1 else 0) = 1) :
    internalArcCount D B + 1 = B.card + (reticulations D ∩ B).card := by
  sorry

/-- Two DAG orientations with the same underlying edges and prescribed indegrees agree. -/
theorem prescribed_indegrees_unique [Fintype V]
    (D D' : RootedOrientation V) (adjacent : V → V → Prop)
    (hD : IsOrientation D adjacent) (hD' : IsOrientation D' adjacent)
    (hdegree : ∀ v, indegree D v = indegree D' v) :
    D.arc = D'.arc := by
  sorry

/-- The completeness direction of the component-placement search. -/
theorem reticulation_search_complete [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] (D : RootedOrientation V)
    (parts : I → Finset V) (rank : I → ℕ) (hbinary : IsBinary D)
    (hentry : ∀ i, enteringArcCount D (parts i) +
      (if D.root ∈ parts i then 1 else 0) = 1)
    (hrank : ∀ i, internalArcCount D (parts i) + 1 = (parts i).card + rank i)
    (houtside : ∀ v ∉ Finset.univ.biUnion parts, indegree D v ≤ 1) :
    Allocated parts rank (reticulations D) := by
  sorry

/-- A finite collection of length-bounded cycles covers at most rL edges. -/
theorem covered_edge_bound [DecidableEq E] [Fintype I] [DecidableEq I]
    (cycles : I → Finset E) (nonbridges : Finset E) (L : ℕ)
    (covered : nonbridges ⊆ Finset.univ.biUnion cycles)
    (hsize : ∀ i, (cycles i).card ≤ L) :
    nonbridges.card ≤ Fintype.card I * L := by
  sorry

/-- Counting all size-r subsets can only increase the number of candidate placements. -/
theorem component_allocation_bound [DecidableEq V] [Fintype I] [DecidableEq I]
    (parts : I → Finset V) (rank : I → ℕ)
    (disjoint : ∀ i j, i ≠ j → Disjoint (parts i) (parts j)) :
    (∏ i, (parts i).card.choose (rank i)) ≤
      (Finset.univ.biUnion parts).card.choose (∑ i, rank i) := by
  sorry

theorem binomial_fpt_bound (b r L : ℕ) (hr : 0 < r) (hb : b ≤ r * L) :
    (b.choose r : ℝ) ≤ (Real.exp 1 * (L : ℝ)) ^ r := by
  sorry

/-- The two directions of the selector reduction once the arms are oriented as in the paper. -/
theorem selector_orientation_equiv [Fintype V] [DecidableEq V]
    (edge : Fin m → Fin m → Prop) (root : V) (option : Fin k → Fin m → V)
    (realize : ∀ p : Fin k → Fin m, ∃ D : RootedOrientation V,
      D.root = root ∧ ∀ i a, option i a ∈ reticulations D ↔ a = p i) :
    (∃ D : RootedOrientation V, AcceptsSelector edge root option D) ↔
      ∃ p : Fin k → Fin m, IsClique edge p := by
  sorry

theorem selector_rank (m k : ℕ) :
    selectorEdges m k + 1 = selectorVertices m k + k := by
  sorry

end BridgeOrientation
