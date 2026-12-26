module
public import CaterpillarMetrics.Rank
public noncomputable section

namespace CaterpillarMetrics

@[simp] private theorem height_fork (a b : Tree) :
    height (fork a b) = 1 + max (height a) (height b) := by
  simp [height, fork, List.ofFn_succ]

@[simp] private theorem perfect_height (h : ℕ) : height (perfect h) = h := by
  induction h with
  | zero => decide
  | succ h ih => simp [perfect, ih, Nat.add_comm]

/-- A binary tree fills every leaf position at its height only when it is perfect. -/
theorem binary_height_capacity (t : Tree) (ht : binary t) :
    leaves t ≤ 2^height t ∧ (leaves t = 2^height t ↔ t = perfect (height t)) := by
  refine binary_induction (P := fun t => leaves t ≤ 2^height t ∧
    (leaves t = 2^height t ↔ t = perfect (height t))) (by simp [leaves, height, perfect]) ?_ t ht
  intro a b ha hb ia ib
  let H := max (height a) (height b)
  have hA : 2^height a ≤ (2:ℕ)^H :=
    Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have hB : 2^height b ≤ (2:ℕ)^H :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hleA := ia.1.trans hA
  have hleB := ib.1.trans hB
  have powHeight : 2^height (fork a b) = (2:ℕ)^H + 2^H := by
    rw [height_fork]
    change 2^(1+H) = (2:ℕ)^H+2^H
    rw [Nat.add_comm 1, pow_succ]
    omega
  constructor
  · rw [powHeight, leaves_fork]
    omega
  · constructor
    · intro h
      rw [powHeight, leaves_fork] at h
      have heqA : leaves a = 2^height a := by omega
      have heqB : leaves b = 2^height b := by omega
      have hpowA : (2:ℕ)^height a = 2^H := by omega
      have hpowB : (2:ℕ)^height b = 2^H := by omega
      have hpows := pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)
      have heightA := hpows hpowA
      have heightB := hpows hpowB
      rw [height_fork]
      change fork a b = perfect (1+H)
      rw [ia.2.mp heqA, ib.2.mp heqB, heightA, heightB, Nat.add_comm 1, perfect]
    · intro heq
      conv_lhs => rw [heq, perfect_leaves]

end CaterpillarMetrics
