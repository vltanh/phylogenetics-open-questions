module

public import Prepyramid.Defs

public section

namespace Prepyramid

open scoped BigOperators

theorem interval_subset_iff {n a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    interval n a b ⊆ interval n c d ↔ c ≤ a ∧ b ≤ d := by
  sorry

theorem same_endpoint_cover {n a b c d e : ℕ} {f : Family n}
    (ha : 1 ≤ a) (hb : b ≤ n) (strict : a < c) (later : c ≤ d)
    (right : d ≤ e) (inside : e ≤ b) (member : interval n c b ∈ f) :
    ¬ arc f (interval n a b) (interval n d e) ∨ c = d ∧ b = e := by
  sorry

theorem five_has_obstruction : obstruction five := by
  sorry

theorem five_obstruction_arcs (edge : Cluster 5 × Cluster 5)
    (member : edge ∈ obstructionArcs) : arc five edge.1 edge.2 := by
  sorry

theorem six_contains_biclique : biclique six 3 3 := by
  sorry

theorem all_bicliques (p q n : ℕ) (hp : 2 ≤ p) (hq : 3 ≤ q)
    (hn : 2 * p + q - 3 ≤ n) : ∃ f : Family n, ordered f ∧ biclique f p q := by
  sorry

theorem balanced_biclique_budget {n : ℕ} (large : 6 ≤ n) :
    3 ≤ (n+3)/3 ∧ 2 * ((n+3)/3) + (n+3)/3 - 3 ≤ n := by
  sorry

end Prepyramid
