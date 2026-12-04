import TransversionCount.Counting

noncomputable section
open scoped BigOperators

namespace TransversionCount

theorem growth_bound (n : ℕ) : 3*(n:ℚ)+1 ≤ (4:ℚ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      push_cast
      have hn : (0:ℚ) ≤ n := Nat.cast_nonneg n
      nlinarith

theorem growth_strict (n : ℕ) (hn : 1 < n) : 3*(n:ℚ)+1 < (4:ℚ)^n := by
  rcases n with _ | n
  · omega
  have h := growth_bound n
  have hn1 : 1 ≤ n := by omega
  have hnQ : (1:ℚ) ≤ n := by exact_mod_cast hn1
  rw [pow_succ]
  push_cast
  nlinarith

theorem growthGap_nonnegative (n : ℕ) : 0 ≤ growthGap n := by
  have h := growth_bound n
  dsimp [growthGap]
  linarith

theorem growthGap_positive (n : ℕ) (hn : 1 < n) : 0 < growthGap n := by
  have h := growth_strict n hn
  dsimp [growthGap]
  linarith

theorem caterpillarSurvivors_positive (n : ℕ) : 0 < caterpillarSurvivors n := by
  dsimp [caterpillarSurvivors]
  positivity

/-- The factorization that gives both the bound and its sharp equality case. -/
theorem extremal_factorization (a b : ℕ) :
    caterpillarSurvivors (a+b) =
      caterpillarSurvivors a*caterpillarSurvivors b - 2*(a:ℚ)*b +
        (14/81:ℚ)*growthGap a*growthGap b := by
  simp only [caterpillarSurvivors, growthGap, pow_add, Nat.cast_add]
  ring

namespace Tree

theorem survivors_cast_fork (l r : Tree) :
    ((Tree.fork l r).survivors : ℚ) =
      (l.survivors:ℚ)*r.survivors - 2*(l.leaves:ℚ)*r.leaves := by
  have h : ((Tree.fork l r).survivors : ℚ) + 2*(l.leaves:ℚ)*r.leaves =
      (l.survivors:ℚ)*r.survivors := by exact_mod_cast survivors_fork l r
  linarith

theorem survivors_upper (t : Tree) :
    (t.survivors:ℚ) ≤ caterpillarSurvivors t.leaves := by
  induction t with
  | leaf => norm_num [survivors_leaf, caterpillarSurvivors, leaves]
  | fork l r il ir =>
      have hp := mul_le_mul il ir (Nat.cast_nonneg r.survivors)
        (caterpillarSurvivors_positive l.leaves).le
      have hg : (0:ℚ) ≤ (14/81:ℚ)*growthGap l.leaves*growthGap r.leaves :=
        mul_nonneg (mul_nonneg (by norm_num) (growthGap_nonnegative _))
          (growthGap_nonnegative _)
      rw [survivors_cast_fork, leaves, extremal_factorization]
      linarith

theorem fork_strict (l r : Tree) (hl : 1 < l.leaves) (hr : 1 < r.leaves) :
    ((Tree.fork l r).survivors:ℚ) < caterpillarSurvivors (l.leaves+r.leaves) := by
  have hp := mul_le_mul (survivors_upper l) (survivors_upper r)
    (Nat.cast_nonneg r.survivors) (caterpillarSurvivors_positive l.leaves).le
  have hg : (0:ℚ) < (14/81:ℚ)*growthGap l.leaves*growthGap r.leaves :=
    mul_pos (mul_pos (by norm_num) (growthGap_positive _ hl)) (growthGap_positive _ hr)
  rw [survivors_cast_fork, extremal_factorization]
  linarith

/-- Equality holds precisely for rooted caterpillars, allowing left/right swaps. -/
theorem survivors_equality_iff (t : Tree) :
    (t.survivors:ℚ) = caterpillarSurvivors t.leaves ↔ t.Caterpillar := by
  induction t with
  | leaf => norm_num [survivors_leaf, leaves, caterpillarSurvivors, Caterpillar]
  | fork l r il ir =>
      cases l with
      | leaf =>
          have hs := survivors_cast_fork Tree.leaf r
          have hu := extremal_factorization 1 r.leaves
          norm_num [survivors_leaf, leaves, caterpillarSurvivors, growthGap] at hs hu
          change ((Tree.fork Tree.leaf r).survivors:ℚ) =
            caterpillarSurvivors (1+r.leaves) ↔ r.Caterpillar
          rw [← ir]
          dsimp [caterpillarSurvivors]
          constructor <;> intro h <;> simp only [leaves, Nat.cast_add, Nat.cast_one] at h ⊢ <;> linarith
      | fork ll lr =>
          cases r with
          | leaf =>
              have hs := survivors_cast_fork (Tree.fork ll lr) Tree.leaf
              have hu := extremal_factorization (Tree.fork ll lr).leaves 1
              norm_num [survivors_leaf, leaves, caterpillarSurvivors, growthGap] at hs hu
              change ((Tree.fork (Tree.fork ll lr) Tree.leaf).survivors:ℚ) =
                caterpillarSurvivors ((Tree.fork ll lr).leaves+1) ↔
                  (Tree.fork ll lr).Caterpillar
              rw [← il]
              dsimp [caterpillarSurvivors]
              constructor <;> intro h <;> simp only [leaves, Nat.cast_add, Nat.cast_one] at h ⊢ <;> linarith
          | fork rl rr =>
              have hl : 1 < (Tree.fork ll lr).leaves := by
                have := leaves_pos ll
                have := leaves_pos lr
                simp only [leaves]
                omega
              have hr : 1 < (Tree.fork rl rr).leaves := by
                have := leaves_pos rl
                have := leaves_pos rr
                simp only [leaves]
                omega
              have hlt := fork_strict (Tree.fork ll lr) (Tree.fork rl rr) hl hr
              simpa only [Caterpillar, iff_false, leaves] using ne_of_lt hlt

/-- Sharp minimum of the full homogeneous source invariant space. -/
theorem minimum_invariant_dimension (t : Tree) :
    (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ≤
      (Module.finrank ℝ t.InvariantSpace : ℚ) := by
  have hs := survivors_upper t
  have ht : (Module.finrank ℝ t.InvariantSpace:ℚ) + t.survivors = (4:ℚ)^t.leaves := by
    exact_mod_cast dimension_survivors t
  dsimp [caterpillarSurvivors] at hs
  linarith

theorem minimum_equality_iff (t : Tree) :
    (Module.finrank ℝ t.InvariantSpace:ℚ) =
      (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ↔ t.Caterpillar := by
  have ht : (Module.finrank ℝ t.InvariantSpace:ℚ) + t.survivors = (4:ℚ)^t.leaves := by
    exact_mod_cast dimension_survivors t
  have he : ((Module.finrank ℝ t.InvariantSpace:ℚ) =
      (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9) ↔
      (t.survivors:ℚ) = caterpillarSurvivors t.leaves := by
    dsimp [caterpillarSurvivors]
    constructor <;> intro h <;> linarith
  exact he.trans (survivors_equality_iff t)

theorem comb_leaves (n : ℕ) : (comb n).leaves = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [comb, leaves, ih]; omega

theorem comb_caterpillar (n : ℕ) : (comb n).Caterpillar := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

theorem comb_dimension (n : ℕ) :
    (Module.finrank ℝ (comb n).InvariantSpace:ℚ) =
      (2*(4:ℚ)^(n+1)-6*(n+1)-2)/9 := by
  have h := (minimum_equality_iff (comb n)).mpr (comb_caterpillar n)
  simpa only [comb_leaves, Nat.cast_add, Nat.cast_one] using h

end Tree
end TransversionCount
