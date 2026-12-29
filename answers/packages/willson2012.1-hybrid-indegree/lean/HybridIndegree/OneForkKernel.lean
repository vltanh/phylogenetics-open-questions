module

public import HybridIndegree.OneForkGraph

@[expose] public section

noncomputable section
namespace HybridIndegree.OneFork

/-- Upper triangle of the common root-path matrix. Only entries involving
a parent with a variable stem depend on the choice of probability. -/
def entry (t : ℝ) (i j : ℕ) : ℝ :=
  match i, j with
  | 0, _ => 0
  | 1, 1 | 1, 2 | 1, 5 | 1, 6 | 2, 5 | 5, 6 => 1
  | 2, 2 | 2, 6 | 5, 5 | 7, 7 | 8, 8 => 2
  | 3, 3 | 3, 7 => (1 / 4) / t
  | 4, 4 | 4, 8 => (1 / 4) / (1 / 2 - t)
  | 6, 6 => 3
  | 9, 9 | 9, 10 => 3 / 2
  | 10, 10 => 5 / 2
  | _, 9 | _, 10 =>
    match i with
    | 1 | 5 => 1 / 2
    | 2 | 6 => 1
    | _ => 1 / 4
  | _, _ => 0

def table (t : ℝ) (i j : V) : ℝ := entry t (min i.val j.val) (max i.val j.val)

variable (t : ForkInterval)

lemma products :
    t.val * ((1 / 4) / t.val) = 1 / 4 ∧
    (1 / 2 - t.val) * ((1 / 4) / (1 / 2 - t.val)) = 1 / 4 :=
  ⟨mul_div_cancel₀ _ (left_pos t).ne', mul_div_cancel₀ _ (right_pos t).ne'⟩

set_option maxHeartbeats 1500000 in
lemma certificate : Covariance graph (law t) (oneForkWeight t.val) (table t.val) := by
  constructor
  · intro i j
    unfold table
    rw [min_comm, max_comm]
  · intro i
    fin_cases i <;>
      norm_num [graph, law, oneForkParents, oneForkProbability, oneForkWeight, table, entry,
        min_def, max_def, (products t).1, (products t).2]
  · intro i j h
    fin_cases j <;> fin_cases i <;> norm_num [Fin.lt_def] at h
    all_goals
      norm_num [graph, law, oneForkParents, oneForkProbability, table, entry,
        min_def, max_def, (products t).1, (products t).2]

lemma displayed (i j : V) :
    treeAverageDistance graph (law t) (oneForkWeight t.val) i j =
    distance (table t.val) i j := by
  rw [treeAverageDistance_eq graph (law t) _ (admissible t).root,
      covariance_unique graph (law t) _ (kernel_covariance _ _ _) (certificate t)]

lemma observed (s : ForkInterval) (i : V) (hi : i ∈ oneForkObserved)
    (j : V) (hj : j ∈ oneForkObserved) : table t.val i j = table s.val i j := by
  simp [oneForkObserved] at hi hj
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma unchanged (s : ForkInterval) (i : V) (hi : i ∈ oneForkObserved)
    (j : V) (hj : j ∈ oneForkObserved) :
    treeAverageDistance graph (law t) (oneForkWeight t.val) i j =
    treeAverageDistance graph (law s) (oneForkWeight s.val) i j := by
  rw [displayed, displayed, distance, distance, observed t s i hi i hi,
    observed t s j hj j hj, observed t s i hi j hj]

end HybridIndegree.OneFork
