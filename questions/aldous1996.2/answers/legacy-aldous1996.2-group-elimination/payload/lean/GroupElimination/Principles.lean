module
public import GroupElimination.Defs
import Mathlib.Tactic

public section
namespace GroupElimination

theorem leaves_pos (t : Pattern) : 0 < leaves t := by
  induction t with
  | block n => simp [leaves]
  | fork l r hl hr => simp only [leaves]; omega

theorem elimination_iff_root (w : Weights) : Elimination w ↔ RootEquations w := by
  constructor
  · intro h c i j hc hi hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simpa [RootTest, joint, leaves, mass] using h c hc (.fork (.block i) (.block j))
  · intro h c hc t
    induction t with
    | block n => simp [joint, leaves, mass]
    | fork l r hl hr =>
      simp only [joint, leaves, mass, hl, hr]
      have e := h c (leaves l) (leaves r) hc (leaves_pos l) (leaves_pos r)
      unfold RootTest at e
      linear_combination (mass w l * mass w r) * e

theorem scale_pos (w : Weights) (n : ℕ) : 0 < scale w n := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih => exact add_pos_of_pos_of_nonneg ih (w.nonneg _ _)

theorem q_left_le (w : Weights) (i j : ℕ) : w.q (i+1) j ≤ w.q i j := by
  linarith [w.nonneg i (j+1), w.pascal i j]

theorem q_right_le (w : Weights) (i j : ℕ) : w.q i (j+1) ≤ w.q i j := by
  linarith [w.nonneg (i+1) j, w.pascal i j]

theorem q_le_first (w : Weights) (i j : ℕ) : w.q i j ≤ w.q 0 j := by
  induction i with
  | zero => rfl
  | succ i ih => exact (q_left_le w i j).trans ih

/-- Strict positivity at the edge follows from Pascal consistency, even for the comb. -/
theorem edge_pos (w : Weights) (k : ℕ) : 0 < w.q 0 k := by
  by_contra! hz
  have hm : Antitone (w.q 0) := antitone_nat_of_succ_le (q_right_le w 0)
  have bound : ∀ i j, k ≤ i ∨ k ≤ j → w.q i j ≤ 0 := by
    intro i j h
    rcases h with h | h
    · rw [w.symm i j]; exact (q_le_first w j i).trans ((hm h).trans hz)
    · exact (q_le_first w i j).trans ((hm h).trans hz)
  have rows : ∀ d i j, 2*k ≤ i+j+d → w.q i j ≤ 0 := by
    intro d
    induction d with
    | zero => intro i j hij; exact bound i j (by omega)
    | succ d ih =>
      intro i j hij
      rw [w.pascal i j]
      exact add_nonpos (ih (i+1) j (by omega)) (ih i (j+1) (by omega))
  have h := rows (2*k) 0 0 (by omega)
  linarith [w.unit]

theorem split_nonneg (w : Weights) (i j : ℕ) : 0 ≤ split w i j :=
  div_nonneg (w.nonneg _ _) (scale_pos w _).le

theorem clade_pos (w : Weights) (c n : ℕ) : 0 < clade w c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [clade]
    | succ n =>
      rw [clade]
      apply Finset.sum_pos'
      · intro j _
        exact mul_nonneg (mul_nonneg (by positivity) (split_nonneg _ _ _)) (ih j j.isLt).le
      · refine ⟨Fin.last n, Finset.mem_univ _, ?_⟩
        have he : 0 < split w (c+(Fin.last n : ℕ)) (n+1-(Fin.last n : ℕ)) := by
          simp only [Fin.val_last, show n+1-n=1 by omega, split, weight, Nat.sub_self]
          exact div_pos (w.symm _ 0 ▸ edge_pos w _) (scale_pos _ _)
        exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (Fin.last n).isLt.le) he)
          (ih _ (Fin.last n).isLt)

theorem pascal_weighted_sum_step (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n+2), ((n+2).choose j : ℝ)*f j) =
    (∑ j ∈ Finset.range (n+2), ((n+1).choose j : ℝ)*f j) +
    ∑ j ∈ Finset.range (n+1), ((n+1).choose j : ℝ)*f (j+1) := by
  rw [Finset.sum_range_succ' (f := fun j => ((n+2).choose j : ℝ)*f j),
      Finset.sum_range_succ' (f := fun j => ((n+1).choose j : ℝ)*f j)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ,
    Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

end GroupElimination
