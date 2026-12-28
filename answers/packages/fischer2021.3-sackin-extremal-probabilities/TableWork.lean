import SackinProbabilities

namespace SackinProbabilities
open Finset

/-- Number of summands visited by `Z` when its successive rows are tabulated,
including the two base entries. Each summand uses one multiplication and one
addition. Each nonbase output then takes one division. -/
def tableWork : ℕ → ℕ
  | 0 => 2
  | k+1 => tableWork k + ∑ t ∈ range (2^(k+1)+1), (antidiagonal t).card

theorem table_work_bound (k : ℕ) : tableWork k ≤ 8*(2^k)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    let q := 2^k
    have qpos : 0<q := by dsimp [q]; positivity
    have row : (∑ t ∈ range (2*q+1),(antidiagonal t).card) ≤ (2*q+1)^2 := by
      calc
        _ ≤ ∑ _ ∈ range (2*q+1),(2*q+1) := sum_le_sum fun t ht => by
          simp only [Nat.card_antidiagonal]; exact mem_range.mp ht
        _ = _ := by simp [pow_two]
    have step : 2^(k+1)=2*q := by dsimp [q];ring
    rw [tableWork,step]
    change tableWork k≤8*q^2 at ih
    nlinarith [Nat.mul_self_le_mul_self (show 2*q+1≤3*q by omega),row]

/-- Computing a successor row can keep the previous row and the output row. -/
theorem table_live_entries (k : ℕ) :
    (2^k+1)+(2^(k+1)+1) = 3*2^k+2 := by ring

theorem one_leaf_probabilities : pdaMinimum 0=1 ∧ (∑ z∈minimumEvent 0,yule z)=1 := by
  classical
  have pos (r : DepthIndices.Tree) : 0<DepthIndices.leaves r := by
    induction r with
    | leaf => decide
    | fork l r il ir => simp only [DepthIndices.leaves];omega
  have m : isMinimum .nil := by
    intro r hr
    cases r with
    | leaf => exact le_rfl
    | fork l r => have := pos l; have := pos r; simp [DepthIndices.leaves] at hr; omega
  have all0 : allTrees 0={.nil} := Tree.treesOfNumNodesEq_zero
  have each (z : Colless.Labelled 0) : isMinimum z.1.val := by
    have h := z.1.property
    change z.1.val ∈ allTrees 0 at h
    rw [all0,mem_singleton] at h;rw [h];exact m
  constructor
  · unfold pdaMinimum
    simp_rw [if_pos (each _)]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,count_codes]
    norm_num [scale]
  · unfold minimumEvent
    rw [all0,sum_filter];simp [m,yule]

end SackinProbabilities
