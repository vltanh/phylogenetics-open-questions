import ClockStretch.Defs

open Filter

namespace ClockStretchSolution

open ClockStretch

private theorem error_range_bdd {I : Type*} [Finite I] (x y : I → ℝ) :
    BddAbove (Set.range fun i => |x i - y i|) := (Set.finite_range _).bddAbove

private theorem error_ge {I : Type*} [Finite I] (x y : I → ℝ) (i : I) :
    |x i - y i| ≤ maxLogError x y := le_csSup (error_range_bdd x y) (Set.mem_range_self i)

private theorem le_error {I : Type*} [Nonempty I] (x y : I → ℝ) (p : ℝ)
    (bound : ∀ i, |x i - y i| ≤ p) : maxLogError x y ≤ p :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact bound i)

private theorem error_symm {I : Type*} (x y : I → ℝ) : maxLogError x y = maxLogError y x := by
  unfold maxLogError
  simp_rw [abs_sub_comm (x _) (y _)]

private theorem error_bdd_below {I : Type*} [Finite I] [Nonempty I]
    (accepted : Set (I → ℝ)) (x : I → ℝ) :
    BddBelow (Set.range fun y : accepted => maxLogError x y.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z,rfl⟩
  let i : I := Classical.choice ‹Nonempty I›
  exact (abs_nonneg _).trans (error_ge x z.1 i)

private theorem stretch_le_add {I : Type*} [Finite I] [Nonempty I]
    (accepted : Set (I → ℝ)) (h : accepted.Nonempty) (x y : I → ℝ) :
    logStretch accepted x ≤ logStretch accepted y + maxLogError x y := by
  letI : Nonempty accepted := Set.nonempty_coe_sort.mpr h
  have triangle (z : I → ℝ) : maxLogError x z ≤ maxLogError y z + maxLogError x y := by
    apply le_error
    intro i
    calc
      _ ≤ |x i - y i| + |y i - z i| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (error_ge x y i) (error_ge y z i) |>.trans_eq (add_comm _ _)
  unfold logStretch
  apply sub_le_iff_le_add.mp
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨z,rfl⟩
  exact sub_le_iff_le_add.mpr ((csInf_le (error_bdd_below accepted x) (Set.mem_range_self z)).trans (triangle z.1))

/-- Log-stretch is 1-Lipschitz in the supremum error of the log distances. -/
theorem stretch_stability {I : Type*} [Fintype I] [Nonempty I]
    (accepted : Set (I → ℝ)) (h : accepted.Nonempty) (x y : I → ℝ) :
    |logStretch accepted x - logStretch accepted y| ≤ maxLogError x y := by
  have hi := stretch_le_add accepted h x y
  have lo := stretch_le_add accepted h y x
  rw [error_symm y x] at lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The minimum of the two signal increments certifies a multiplicative distance interval. -/
theorem signal_to_log_budget (g : ℝ → ℝ)
    (strict : StrictMonoOn g (Set.Ioi 0)) (x y eps : ℝ)
    (x_pos : 0 < x) (y_pos : 0 < y) (eps_pos : 0 < eps)
    (controlled : |g y - g x| ≤ signalTolerance g eps x) :
    |Real.log y - Real.log x| ≤ eps := by
  have hi : g y - g x ≤ g (x * Real.exp eps) - g x :=
    (le_abs_self _).trans (controlled.trans (min_le_left _ _))
  have lo : g x - g y ≤ g x - g (x * Real.exp (-eps)) := by
    rw [← neg_sub]
    exact (neg_le_abs _).trans (controlled.trans (min_le_right _ _))
  have upper : y ≤ x * Real.exp eps := by
    by_contra! wrong
    have bad : g (x * Real.exp eps) < g y := strict (mul_pos x_pos (Real.exp_pos eps)) y_pos wrong
    linarith
  have lower : x * Real.exp (-eps) ≤ y := by
    by_contra! wrong
    have bad : g y < g (x * Real.exp (-eps)) := strict y_pos (mul_pos x_pos (Real.exp_pos (-eps))) wrong
    linarith
  have u : Real.log y ≤ Real.log (x * Real.exp eps) :=
    Real.strictMonoOn_log.monotoneOn y_pos (mul_pos x_pos (Real.exp_pos eps)) upper
  have l : Real.log (x * Real.exp (-eps)) ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn (mul_pos x_pos (Real.exp_pos (-eps))) y_pos lower
  rw [Real.log_mul x_pos.ne' (Real.exp_pos eps).ne', Real.log_exp] at u
  rw [Real.log_mul x_pos.ne' (Real.exp_pos (-eps)).ne', Real.log_exp] at l
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem shift_equal {I : Type*} (accepted : Set (I → ℝ))
    (scale : ∀ y ∈ accepted, ∀ k : ℝ, (fun i => y i + k) ∈ accepted)
    (y : I → ℝ) (k : ℝ) : logStretch accepted (fun i => y i + k) = logStretch accepted y := by
  unfold logStretch
  congr 1
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨fun i => z.1 i + (-k), scale z.1 z.2 (-k)⟩, ?_⟩
    apply congrArg (fun f : I → ℝ => sSup (Set.range f))
    funext i
    congr 1
    ring
  · rintro ⟨z,rfl⟩
    refine ⟨⟨fun i => z.1 i + k, scale z.1 z.2 k⟩, ?_⟩
    apply congrArg (fun f : I → ℝ => sSup (Set.range f))
    funext i
    congr 1
    ring

/-- Translating the log scale centers a one-sided error band. -/
theorem bounded_rate_log_stretch {I : Type*} [Fintype I] [Nonempty I]
    (accepted : Set (I → ℝ)) (nonempty : accepted.Nonempty)
    (scale : ∀ y ∈ accepted, ∀ k : ℝ, (fun i => y i + k) ∈ accepted)
    (x y : I → ℝ) (gap : ℝ)
    (between : ∀ i, x i - gap ≤ y i ∧ y i ≤ x i) :
    |logStretch accepted x - logStretch accepted y| ≤ gap / 2 := by
  let shifted := fun i => y i + gap / 2
  have h := stretch_stability accepted nonempty x shifted
  rw [shift_equal accepted scale y (gap / 2)] at h
  exact h.trans (le_error x shifted _ (fun i => abs_le.mpr ⟨by dsimp [shifted]; linarith [(between i).2],
                                                           by dsimp [shifted]; linarith [(between i).1]⟩))

end ClockStretchSolution
