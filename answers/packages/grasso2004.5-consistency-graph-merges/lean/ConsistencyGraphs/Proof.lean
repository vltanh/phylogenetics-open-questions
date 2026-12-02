module

public import ConsistencyGraphs.Model

@[expose] public section

open scoped BigOperators

namespace ConsistencyGraphsChallenge

open ConsistencyGraphs

variable {A B R X : Type*}

theorem unique_crossing (x y node : List Bool)
    (hx : ¬ List.IsPrefix x y) (hy : ¬ List.IsPrefix y x) :
    guidePrefix x y = node ↔ oppositeChildren node x y := by
  sorry

theorem pool_witnesses [Fintype R] (w : R → R → ℝ) (α : R → ℝ)
    (U V : Finset R) :
    pool (library w) α U V =
      pool w α U V + ∑ z : R, pool (fun a b => min (w a z) (w z b)) α U V := by
  sorry

theorem factor_predecessors (P : Finset A) (Q : Finset B)
    (s : A → B → Score) (g : A → Score) (h : B → Score) :
    predecessorProduct P Q s g h = predecessorStaged P Q s g h := by
  sorry

theorem matched_path_orders {k : ℕ} (E : X → X → Prop) (he : IsAcyclic E)
    (path : Fin k → X) (hpath : ∀ i j, i < j → Relation.TransGen E (path i) (path j))
    (tag : X → Option (Fin k))
    (htag : ∀ x i, tag x = some i → x = path i) :
    ForwardTags E tag := by
  sorry

theorem acyclic_quotient {k : ℕ} (E : A → A → Prop) (F : B → B → Prop)
    (l : A → Option (Fin k)) (r : B → Option (Fin k))
    (he : IsAcyclic E) (hf : IsAcyclic F) (hl : UniqueTag l) (hr : UniqueTag r)
    (ol : ForwardTags E l) (orr : ForwardTags F r) :
    IsAcyclic (mergedEdges E F l r) := by
  sorry

end ConsistencyGraphsChallenge
