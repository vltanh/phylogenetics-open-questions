module

public import SubnetworkDistance.Defs

public section

namespace SubnetworkDistance

open scoped BigOperators

theorem cone_closed (G : Graph) (t u : ℕ) (h : Valid G) (hc : ChildCondition G t)
    (hu : u ∈ G.nodes) :
    Valid (cone G u) ∧ Rooted (cone G u) ∧ ChildCondition (cone G u) t := by
  sorry

theorem bounded_indegree_child (G : Graph) (d : ℕ)
    (h : ∀ v ∈ G.nodes, 1 < (parents G v).card → (parents G v).card ≤ d) :
    ChildCondition G (max 1 d) := by
  sorry

theorem split_discrete (G : Graph) (t : ℕ) (h : Valid G) (hc : ChildCondition G t)
    (x y : ℕ) (hx : x ∈ G.nodes) (hy : y ∈ G.nodes) :
    partitionAt G t G.nodes.card x y ↔ x = y := by
  sorry

theorem address_unique (G : Graph) (h : Valid G) (u v a n : ℕ)
    (hu : u ∈ G.nodes) (hv : v ∈ G.nodes)
    (p : HasAddress G u a n) (q : HasAddress G v a n) : u = v := by
  sorry

theorem address_exists (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u : ℕ) (hu : u ∈ G.nodes) : ∃ a n, HasAddress G u a n := by
  sorry

theorem canonical_keys_injective (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u v : ℕ) (hu : u ∈ G.nodes) (hv : v ∈ G.nodes) (he : key G u = key G v) : u = v := by
  sorry

theorem arcs_from_keys (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u v : ℕ) (hu : u ∈ G.nodes) (hv : v ∈ G.nodes) :
    (key G u, key G v) ∈ (keyCode G).2 ↔ arc G u v := by
  sorry

theorem labels_from_keys (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u : ℕ) (hu : u ∈ G.nodes) :
    G.label u = if (key G u).2 = 0 then some (key G u).1 else none := by
  sorry

end SubnetworkDistance
