module

public import NNISPRGap.Offer

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

private theorem proposal_loss {Ω : Type} {w : Distribution Ω} (hw : ∀ x, 0 < w x)
    (x y : Ω) : accept w x y * (Real.log (w x) - Real.log (w y)) ≤ 1 := by
  unfold accept
  rcases le_total (w x) (w y) with h | h
  · rw [min_eq_left ((one_le_div (hw x)).mpr h), one_mul]
    exact (sub_nonpos.mpr (Real.log_le_log (hw x) h)).trans zero_le_one
  · rw [min_eq_right ((div_le_one (hw x)).mpr h)]
    have hr := div_pos (hw y) (hw x)
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hw x) (hw y))) hr.le
    rw [Real.log_div (hw x).ne' (hw y).ne', mul_sub (w y / w x) (w x / w y),
      div_mul_div_cancel₀ (hw x).ne', div_self (hw y).ne', mul_one] at hlog
    exact hlog.trans (sub_le_self _ hr.le)

private theorem metropolis_difference {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {w : Distribution Ω} {Q : Kernel Ω} (hQ : stochastic Q) (z x : Ω) :
    potential w z x + 1 - ∑ y, metropolis w Q x y * potential w z y =
      ∑ y, Q x y * (1 - accept w x y * (Real.log (w x) - Real.log (w y))) := by
  have hmean : (∑ y, metropolis w Q x y * potential w z y) =
      ∑ y, (Q x y * accept w x y * potential w z y +
        Q x y * (1 - accept w x y) * potential w z x) := by
    simp only [metropolis, add_mul, ite_mul, zero_mul, sum_add_distrib,
      Fintype.sum_ite_eq', sum_mul]
  have hconst : potential w z x + 1 = ∑ y, Q x y * (potential w z x + 1) := by
    rw [← sum_mul, (hQ x).2, one_mul]
  rw [hmean, hconst, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold potential
  ring

/-- **Equation 15** (`eq:metrodrift`). Expected log-weight drift with a single uniform proposal. -/
theorem metropolis_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    drift (metropolis w (proposal k)) (potential w z) z 1 (g/(8*(n:ℝ)^2)) := by
  obtain ⟨hQ, _, hshare⟩ := uniform_proposal hn hk
  intro x
  rw [le_sub_comm, metropolis_difference hQ]
  have hcost (y : Ω) (_ : y ∈ univ) :
      0 ≤ proposal k x y * (1 - accept w x y * (Real.log (w x) - Real.log (w y))) :=
    mul_nonneg ((hQ x).1 y) (sub_nonneg.mpr (proposal_loss hw x y))
  split
  · exact sum_nonneg hcost
  · rename_i hx
    obtain ⟨B, hxB, hB, y, hyB, hy⟩ := hi x hx
    have hxy := hshare x y ⟨B, hxB, hB, hyB⟩
    have hweight : w x ≤ w y :=
      (Real.log_le_log_iff (hw x) (hw y)).mp (by linarith only [hg, hy])
    refine le_trans ?_ (single_le_sum hcost (mem_univ y))
    rw [accept, min_eq_left ((one_le_div (hw x)).mpr hweight), one_mul]
    calc
      _ = 1 / (8 * (n:ℝ)^2) * g := by ring
      _ ≤ proposal k x y * g := mul_le_mul_of_nonneg_right hxy hg.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hy]) ((hQ x).1 y)

end NNISPRGap
