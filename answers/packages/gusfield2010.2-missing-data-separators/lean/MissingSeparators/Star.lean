module

public import MissingSeparators.CountDefs
public import MissingSeparators.Main

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical
variable {n : ℕ} {f g : Fin n → Bool} {S T : Set (Vertex n)}

open SimpleGraph

/-- `lem:star` The star is a tree and its leaves are exactly the taxon vertices. -/
theorem star_model (n : ℕ) :
    (SimpleGraph.starGraph (none : StarVertex n)).IsTree ∧
    (∀ x y, (SimpleGraph.starGraph (none : StarVertex n)).Adj x y ↔ starAdj x y) ∧
    (∀ x, (SimpleGraph.starGraph (none : StarVertex n)).degree x = 1 ↔ ∃ r : Row n, x = some r) ∧
    ConvexStarCompletion n := by
  refine ⟨isTree_starGraph _,?_,?_,convex_star_completion n⟩
  · rintro (_|r) (_|s) <;> simp [starGraph_adj,starAdj]
  · rintro (_|r)
    · rw [degree_starGraph_center]
      simp [row_card]
    · simp [degree_starGraph_of_ne_center]

end MissingSeparators
