import HyperplaneHardness.Defs

noncomputable section
open scoped BigOperators
namespace HyperplaneHardness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- A margin at one coordinate is a lower bound on the full residual. -/
theorem gap_lower (z : ι → ℝ) (i : ι) (c : ℝ)
    (h : ∀ j, j ≠ i → c ≤ z j - z i) : c ≤ gap z := by
  apply le_trans _ (Finset.le_sup' _ (Finset.mem_univ i))
  apply Finset.le_inf'
  intro j hj
  exact h j (Finset.mem_erase.mp hj).1

/-- To bound the residual above, provide a sufficiently close competitor at every coordinate. -/
theorem gap_upper (z : ι → ℝ) (c : ℝ)
    (h : ∀ i, ∃ j, j ≠ i ∧ z j - z i ≤ c) : gap z ≤ c := by
  apply Finset.sup'_le
  intro i hi
  obtain ⟨j, hji, hj⟩ := h i
  exact le_trans (Finset.inf'_le _ (by simp [hji])) hj

theorem gap_nonneg (z : ι → ℝ) : 0 ≤ gap z := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  apply gap_lower z i 0
  intro j hji
  exact sub_nonneg.mpr (hmin j (Finset.mem_univ j))

/-- The formula really is second-smallest minus smallest, including ties. -/
theorem gap_two_smallest (z : ι → ℝ) (i j : ι) (hji : j ≠ i)
    (hij : z i ≤ z j) (hsecond : ∀ k, k ≠ i → z j ≤ z k) :
    gap z = z j - z i := by
  apply le_antisymm
  · apply gap_upper
    intro k
    by_cases hk : k = i
    · subst k
      exact ⟨j, hji, le_rfl⟩
    · refine ⟨i, Ne.symm hk, ?_⟩
      have h := hsecond k hk
      linarith
  · apply gap_lower z i
    intro k hk
    linarith [hsecond k hk]

theorem gap_add_constant (z : ι → ℝ) (c : ℝ) :
    gap (fun i => z i + c) = gap z := by
  simp only [gap, add_sub_add_right_eq_sub]

/-- The gap is zero when two coordinates tie at a global minimum. -/
theorem gap_two_minima (z : ι → ℝ) (i j : ι) (hji : j ≠ i)
    (heq : z i = z j) (hmin : ∀ k, z i ≤ z k) : gap z = 0 := by
  rw [gap_two_smallest z i j hji (le_of_eq heq)
    (fun k _ => by rw [← heq]; exact hmin k), heq, sub_self]

end HyperplaneHardness
