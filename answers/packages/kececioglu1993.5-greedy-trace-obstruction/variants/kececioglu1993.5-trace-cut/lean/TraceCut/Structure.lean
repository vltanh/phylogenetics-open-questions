module

public import TraceCut.Defs

@[expose] public section
namespace TraceCut

theorem max_degree_two {n : ℕ} (v : Vertex n) : (neighbors v).card ≤ 2 := by
  cases v <;> simp [neighbors]

/-- Every listed input edge has a degree-one endpoint. Together with the
explicit neighbor lists, this is the star-forest certificate used in the paper. -/
theorem every_edge_has_leaf {n : ℕ} (e : Edge n) :
    (neighbors (endpoints e).1).card = 1 := by
  cases e <;> simp [endpoints, neighbors]

theorem pairwise_compatible (n : ℕ) : PairwiseCompatible n := by
  intro e f hleft hright
  cases e <;> cases f <;>
    simp [endpoints, row, position] at hleft hright ⊢

end TraceCut
