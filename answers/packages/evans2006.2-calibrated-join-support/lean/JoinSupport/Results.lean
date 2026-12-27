import JoinSupport.Model

namespace JoinSupport
open scoped BigOperators

variable {J H T : Type*} [DecidableEq J] [Fintype J] [Fintype H]
  [DecidableEq T] [Fintype T]
variable (G : Histories J H T) (w : T → ℚ)

theorem prefix_partition (p : List J) (hp : p.length < G.depth) :
    prefixMass G w p = ∑ j : J, prefixMass G w (p ++ [j]) := by
  sorry

theorem calibrated_history (h : H) (hw : ∀ t, 0 ≤ w t)
    (hpos : 0 < w (G.terminal h)) :
    historyProbability G w [] (G.moves h) =
      rate G w (G.terminal h) / reachableWeight G w := by
  sorry

theorem calibrated_terminal (t : T) (hw : ∀ a, 0 ≤ w a)
    (hpos : 0 < reachableWeight G w) :
    (∑ h ∈ (Finset.univ.filter fun h => G.terminal h = t),
      historyProbability G w [] (G.moves h)) =
      normalize w (reach G) t := by
  sorry

theorem best_reachable_restriction (hw : ∀ t, 0 ≤ w t)
    (hpos : 0 < reachableWeight G w) :
    let p := normalize w Finset.univ
    let loss := (∑ t ∈ (Finset.univ \ reach G), w t) / (∑ t, w t)
    totalVariation p (normalize w (reach G)) = loss ∧
      ∀ q : T → ℚ, (∀ t, 0 ≤ q t) → (∑ t, q t) = 1 →
        (∀ t ∉ reach G, q t = 0) → loss ≤ totalVariation p q := by
  sorry

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (A : SimpleGraph V) [DecidableRel A.Adj]

theorem rooted_hook (tree : A.IsTree) (c : V) (parent : V → V)
    (hp : IsCenterParent A c parent) :
    (rootedCount A c : ℚ) =
      ((Fintype.card V - 1).factorial : ℚ) /
        ∏ x ∈ Finset.univ.erase c, (side A x (parent x) : ℚ) := by
  sorry

theorem reroot_count (tree : A.IsTree) (x y : V) (adj : A.Adj x y) :
    (rootedCount A y : ℚ) =
      (rootedCount A x : ℚ) * (side A y x : ℚ) / (side A x y : ℚ) := by
  sorry

theorem messages_exist_and_agree (tree : A.IsTree) :
    (∃ b, messageEquations A b) ∧
      ∀ b b', messageEquations A b → messageEquations A b' →
        ∀ x y, A.Adj x y → b x y = b' x y := by
  sorry

theorem first_join_count (tree : A.IsTree) (v y : V)
    (hv : (neighbors A Finset.univ v).card = 1) (adj : A.Adj v y)
    (b : V → V → ℚ) (hb : messageEquations A b) :
    (totalDelete A (Finset.univ.erase v) : ℚ) =
      b v y / ((Fintype.card V : ℚ) - 1) := by
  sorry

end JoinSupport
