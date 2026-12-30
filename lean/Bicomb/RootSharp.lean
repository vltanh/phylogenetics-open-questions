module

public import Bicomb.RootArray
public import Bicomb.PdaDefs

@[expose] public noncomputable section

namespace Bicomb.RootArray

/-- Both sides of the allocation receive labels. -/
def crossWeight (x : ℝ) (i j : ℕ) : ℝ :=
  (x^(i+1) * (1-x)^(j+1) + x^(j+1) * (1-x)^(i+1)) / (oddProd i * oddProd j)

/-- All labels go to one side, whose tree is uniform. -/
def unsplitWeight (x : ℝ) (n : ℕ) : ℝ :=
  (x^(n+1) + (1-x)^(n+1)) / oddProd n

private theorem cross_down (x : ℝ) (i j : ℕ) :
    crossWeight x i j =
      (2*(i:ℝ)+1) * crossWeight x (i+1) j + (2*(j:ℝ)+1) * crossWeight x i (j+1) := by
  unfold crossWeight
  rw [oddProd_succ, oddProd_succ]
  field_simp [(oddProd_pos i).ne', (oddProd_pos j).ne']
  ring

private theorem unsplit_down (x : ℝ) (n : ℕ) :
    unsplitWeight x n = (2*(n:ℝ)+1) * unsplitWeight x (n+1) + crossWeight x 0 n := by
  unfold unsplitWeight crossWeight
  rw [oddProd_succ, oddProd_zero]
  field_simp [(oddProd_pos n).ne']
  ring

/-- Independent allocation with probability `x` to the first side, with PDA trees
on occupied sides. An unoccupied side contributes no root split. -/
def graft (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : RootArray where
  w i j := crossWeight x i j + unsplitWeight x (i+j+1)
  base := by
    norm_num [crossWeight, unsplitWeight, oddProd_succ, oddProd_zero]
    ring
  nonneg i j := by
    have hy := sub_nonneg.mpr hx'
    exact add_nonneg
      (div_nonneg (by positivity) (mul_pos (oddProd_pos i) (oddProd_pos j)).le)
      (div_nonneg (by positivity) (oddProd_pos _).le)
  symm i j := by
    simp only [crossWeight, Nat.add_comm j i, mul_comm (oddProd j) (oddProd i)]
    ring
  down i j := by
    rw [show i+1+j+1 = i+j+1+1 by omega, show i+(j+1)+1 = i+j+1+1 by omega,
      Nat.zero_add, cross_down x i j, unsplit_down x (i+j+1)]
    push_cast
    ring

/-- Mixing probability `p` selects the first array for the whole tree. -/
def mix (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (a b : RootArray) : RootArray where
  w i j := p * a.w i j + (1-p) * b.w i j
  base := by rw [a.base,b.base]; ring
  nonneg i j := add_nonneg (mul_nonneg hp (a.nonneg i j))
    (mul_nonneg (sub_nonneg.mpr hp') (b.nonneg i j))
  symm i j := by rw [a.symm i j, b.symm i j]
  down i j := by rw [a.down i j,b.down i j]; ring

/-- A rational mixture with a noncanonical balanced quartet law. -/
def sharp : RootArray :=
  mix (31744/99935) (by norm_num) (by norm_num)
    (graft (5/16) (by norm_num) (by norm_num)) (graft 0 le_rfl zero_le_one)

theorem sharp_pos (i j : ℕ) : 0 < sharp.w i j := by
  unfold sharp mix
  refine add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (RootArray.nonneg _ i j)) (mul_pos (by norm_num) ?_)
  change 0 < crossWeight 0 i j + unsplitWeight 0 (i+j+1)
  simp only [crossWeight, unsplitWeight, zero_pow (Nat.succ_ne_zero _), sub_zero, one_pow,
    zero_mul, zero_add, zero_div]
  exact div_pos one_pos (oddProd_pos _)

theorem sharp_quartet : sharp.w 1 1 = 63/790 := by
  norm_num [sharp, mix, graft, crossWeight, unsplitWeight, oddProd_succ, oddProd_zero]

theorem sharp_test : sharp.test 0 := by
  norm_num [test, joint, sharp, mix, graft, crossWeight, unsplitWeight, oddProd_succ, oddProd_zero]

theorem sharp_not_test : ¬ sharp.test 1 := by
  intro h
  rcases sharp.dichotomy sharp_test h with h | h <;> norm_num [sharp_quartet] at h

theorem sharp_witness : ∃ p : RootArray, (∀ i j, 0 < p.w i j) ∧
    p.test 0 ∧ p.w 1 1 ≠ 1/15 ∧ p.w 1 1 ≠ 1/12 := by
  exact ⟨sharp, sharp_pos, sharp_test, by norm_num [sharp_quartet], by norm_num [sharp_quartet]⟩

end Bicomb.RootArray
