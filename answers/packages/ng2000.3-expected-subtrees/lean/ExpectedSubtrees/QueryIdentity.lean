module

public import ExpectedSubtrees.Promises

@[expose] public section

namespace ExpectedSubtrees

namespace BTree

theorem Same.leafCount {α : Type} {T S : BTree α} (h : Same T S) :
    T.leafCount = S.leafCount := by
  induction h with
  | leaf a => rfl
  | fork hl hr il ir => simp only [BTree.leafCount, il, ir]
  | swap hl hr il ir => simp only [BTree.leafCount, il, ir, Nat.add_comm]

theorem Same.symm {α : Type} {T S : BTree α} (h : Same T S) : Same S T := by
  induction h with
  | leaf a => exact .leaf a
  | fork hl hr il ir => exact .fork il ir
  | swap hl hr il ir => exact .swap ir il

end BTree

theorem trueTree_block_identity {m : Nat} (i j : Fin m)
    (h : BTree.Same (trueTree i) (trueTree j)) : i = j := by
  have hm := (h.mem (lab i 0)).mp (by simp [lab])
  simpa [lab] using hm

theorem separation_not_same_single {m : Nat} (i j k : Fin m) (hij : i ≠ j)
    (p q r : Fin 3) : ¬ BTree.Same (sepTree i j p q r) (trueTree k) := by
  intro h
  have hi := (h.mem (lab i p)).mp (by simp [sepTree, BTree.Mem])
  have hj := (h.mem (lab j r)).mp (by simp [sepTree, BTree.Mem])
  have hik : i = k := by simpa [lab] using hi
  have hjk : j = k := by simpa [lab] using hj
  exact hij (hik.trans hjk.symm)

variable {K : Type} [Field K] [LinearOrder K]

/-- The assigned probability depends on the unordered rooted subtree, not on
its ordered syntax. Thus deduplicating query isomorphism classes defines f. -/
theorem query_values_same {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : Query E a q p) (hr : Query E a s r)
    (he : BTree.Same q s) : p = r := by
  have hc := he.leafCount
  have hnone := he.mem none
  cases hp <;> cases hr <;> try rfl
  all_goals simp only [sepTree, anchorTree, trueTree, pairTree, BTree.leafCount] at hc
  all_goals try omega
  all_goals simp [sepTree, anchorTree, trueTree, BTree.Mem, lab] at hnone
  all_goals
    try first
      | exact False.elim (separation_not_same_single _ _ _ (by assumption) _ _ _ he)
      | exact False.elim (separation_not_same_single _ _ _ (by assumption) _ _ _ he.symm)
  all_goals
    have hi := trueTree_block_identity _ _ he
    first
      | exact False.elim ((variable_ne_gate _ _) hi)
      | exact False.elim ((variable_ne_gate _ _) hi.symm)

end ExpectedSubtrees
