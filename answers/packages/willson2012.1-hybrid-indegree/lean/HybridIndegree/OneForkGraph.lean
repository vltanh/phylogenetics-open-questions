module

public import HybridIndegree.OneForkDefs
public import HybridIndegree.Displayed
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace HybridIndegree
namespace OneFork

abbrev V := Vertex 10

def graph : Network 10 where
  parents := oneForkParents
  earlier := by decide
  rootParents := rfl
  nonempty := by decide

lemma blocked {i j : V} (hne : i ≠ j)
    (earlier : ∀ p ∈ oneForkParents j, p < i) : ¬ graph.Ancestor i j := by
  intro h
  cases h with
  | refl => exact hne rfl
  | tail prev edge => exact (not_lt_of_ge (graph.ancestor_le prev)) (earlier _ edge)

def normal : NormalNetwork 10 where
  toNetwork := graph
  observed := oneForkObserved
  rootObserved := by decide
  treeChild := by decide
  notUnary := by decide
  noShortcut := by
    have smaller : ∀ h i j, i ∈ oneForkParents h → j ∈ oneForkParents h →
        i ≠ j → ∀ p ∈ oneForkParents j, p < i := by decide
    intro h i j hi hj hne
    exact blocked hne (smaller h i j hi hj hne)

lemma direct : DirectSide normal 9 2 1 5 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, ?_⟩
  have smaller : ∀ q ∈ oneForkParents 9, q ≠ 2 →
      1 ≠ q ∧ ∀ p ∈ oneForkParents q, p < 1 := by decide
  intro q hq hn
  exact blocked (smaller q hq hn).1 (smaller q hq hn).2

variable (t : ForkInterval)

lemma left_pos : 0 < t.val := by linarith [t.2.1]
lemma right_pos : 0 < 1 / 2 - t.val := by linarith [t.2.2]

def law : ParentLaw graph where
  probability := oneForkProbability t.val
  positive := by
    intro v p _
    unfold oneForkProbability
    split
    · split
      · norm_num
      · split
        · exact left_pos t
        · exact right_pos t
    · norm_num
  normalized := by
    intro v hv
    fin_cases v
    · exact (hv rfl).elim
    all_goals norm_num [graph, oneForkParents, oneForkProbability]

lemma strict : ∀ v, graph.Normal v → 0 < oneForkWeight t.val v := by
  have hp := left_pos t
  have hq := right_pos t
  have h1 : (1 / 4 : ℝ) / t.val < 2 := (div_lt_iff₀ hp).2 (by linarith [t.2.1])
  have h2 : (1 / 4 : ℝ) / (1 / 2 - t.val) < 2 :=
    (div_lt_iff₀ hq).2 (by linarith [t.2.2])
  intro v
  fin_cases v <;> norm_num [Network.Normal, graph, oneForkParents, oneForkWeight]
  all_goals first | positivity | linarith

lemma admissible : AdmissibleWeight graph (oneForkWeight t.val) := by
  constructor
  · intro v
    have trichotomy : ∀ u, graph.Normal u ∨ u = 0 ∨ u = 9 := by
      unfold Network.Normal
      decide
    rcases trichotomy v with h | rfl | rfl
    · exact (strict t v h).le
    · exact le_refl _
    · exact le_refl _
  · rfl
  · have unique : ∀ v, 2 ≤ (graph.parents v).card → v = 9 := by decide
    intro v hv
    rw [unique v hv]
    rfl

end OneFork
end HybridIndegree
