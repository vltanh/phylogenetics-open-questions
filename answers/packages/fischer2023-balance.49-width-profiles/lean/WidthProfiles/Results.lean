module
public import WidthProfiles.Defs
import all WidthProfiles.Defs
public noncomputable section

namespace WidthProfiles

theorem next_level (h : ℕ) (t : Tree) : level false (h+1) t = 2*level true h t := by
  have atRoot (u : Tree) : level false 0 u = 1 := by cases u <;> rfl
  induction h generalizing t with
  | zero => cases t <;> simp [level, atRoot]
  | succ h ih => cases t <;> simp [level, ih, Nat.mul_add]

theorem Tree.leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t with
  | leaf => decide
  | fork a b ha hb => simp only [Tree.leaves]; omega

theorem level_zero_beyond (t : Tree) (h : ℕ) (ht : t.leaves ≤ h+1) :
    level true h t = 0 := by
  induction t generalizing h with
  | leaf => cases h <;> rfl
  | fork a b ha hb =>
      have hap := a.leaves_pos
      have hbp := b.leaves_pos
      simp only [Tree.leaves] at ht
      cases h with
      | zero => omega
      | succ h =>
          rw [level, ha h (by omega), hb h (by omega)]

theorem internal_level_bound (h : ℕ) (t : Tree) : 2 * level true h t ≤ t.leaves := by
  induction t generalizing h with
  | leaf => cases h <;> simp [level, Tree.leaves]
  | fork a b ha hb =>
      cases h with
      | zero =>
          have hap := a.leaves_pos
          have hbp := b.leaves_pos
          simp only [level, Tree.leaves]
          omega
      | succ h =>
          simp only [level, Tree.leaves, Nat.mul_add]
          exact Nat.add_le_add (ha h) (hb h)

theorem internal_width_bound (t : Tree) : width true t ≤ t.leaves / 2 := by
  apply Finset.sup_le
  intro h _
  have hb := internal_level_bound h t
  omega

theorem internal_width_pos (t : Tree) (ht : 2 ≤ t.leaves) : 0 < width true t := by
  have h0 : level true 0 t ≤ width true t := Finset.le_sup (f := fun i => level true i t) (Finset.mem_range.mpr (show 0 < t.leaves by omega))
  cases t with
  | leaf => simp [Tree.leaves] at ht
  | fork a b => simp only [level] at h0; omega

theorem all_width (t : Tree) (ht : 2 ≤ t.leaves) : width false t = 2*width true t := by
  apply le_antisymm
  · apply Finset.sup_le
    intro h hh
    have hh := Finset.mem_range.mp hh
    cases h with
    | zero =>
        have hw := internal_width_pos t ht
        have h0 : level false 0 t = 1 := by cases t <;> rfl
        rw [h0]
        omega
    | succ h =>
        rw [next_level]
        exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun i => level true i t)
          (Finset.mem_range.mpr (by omega)))
  · have hw : width true t ≤ width false t / 2 := by
      apply Finset.sup_le
      intro h hh
      have hh := Finset.mem_range.mp hh
      by_cases hs : h+1 < t.leaves
      · have hu : level false (h+1) t ≤ width false t :=
          Finset.le_sup (f := fun i => level false i t) (Finset.mem_range.mpr hs)
        rw [next_level] at hu
        omega
      · rw [level_zero_beyond t h (by omega)]
        exact Nat.zero_le _
    omega

theorem leaves_of_mem_shapes {n : ℕ} {t : Tree} (ht : t ∈ shapes n) : t.leaves = n :=
  (Finset.mem_filter.mp ht).2

theorem cdf_mass_mono (m : Model) (n c d : ℕ) (hcd : c ≤ d) :
    cdfMass m n c ≤ cdfMass m n d := by
  unfold cdfMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs, hc.trans hcd⟩
  · intro _ _ _
    exact Nat.zero_le _

theorem cdf_mass_step (m : Model) (n c : ℕ) :
    (cdfMass m n (c+1) : ℚ) - (cdfMass m n c : ℚ) =
      ∑ t ∈ (shapes n).filter (fun t => width true t = c+1), (weight m t : ℚ) := by
  unfold cdfMass
  push_cast
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : width true t ≤ c
  · have h₁ : width true t ≤ c+1 := by omega
    have h₂ : width true t ≠ c+1 := by omega
    simp [h, h₁, h₂]
  · by_cases h₁ : width true t ≤ c+1
    · have h₂ : width true t = c+1 := by omega
      simp [h, h₁, h₂]
    · have h₂ : width true t ≠ c+1 := by omega
      simp [h, h₁, h₂]

theorem cdf_mass_at_width_cap (m : Model) (n : ℕ) :
    cdfMass m n (n/2) = ∑ t ∈ shapes n, weight m t := by
  unfold cdfMass
  congr 1
  apply Finset.filter_true_of_mem
  intro t ht
  rw [← leaves_of_mem_shapes ht]
  exact internal_width_bound t

/-- Width moments from the consecutive differences of the actual weighted CDF. -/
theorem moment_from_cdf (m : Model) (n d : ℕ) (hn : 2 ≤ n) :
    moment m n d =
      (∑ j ∈ Finset.range (n/2), ((2*(j+1) : ℕ) : ℚ)^d *
        ((cdfMass m n (j+1) : ℚ) - (cdfMass m n j : ℚ))) / (total m n : ℚ) := by
  unfold moment
  congr 1
  simp only [cdf_mass_step, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have hn' : 2 ≤ t.leaves := by rwa [leaves_of_mem_shapes ht]
  have hp := internal_width_pos t hn'
  have hb := internal_width_bound t
  rw [leaves_of_mem_shapes ht] at hb
  let j := width true t - 1
  have hj : j+1 = width true t := by dsimp [j]; omega
  have hjmem : j ∈ Finset.range (n/2) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem j hjmem]
  · rw [← hj, all_width t hn', ← hj]
    simp
    ring
  · intro k _ hk
    have hk' : width true t ≠ k+1 := by omega
    simp [hk']

theorem exact_moments_of_frontier (m : Model) (n d : ℕ) (hn : 2 ≤ n)
    (h : ∀ c, frontier m n c = cdfMass m n c) :
    moment m n d = exactMoment m n d := by
  rw [moment_from_cdf m n d hn]
  unfold exactMoment
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [h i, h (i+1)]

theorem exact_variance_of_frontier (m : Model) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ c, frontier m n c = cdfMass m n c) :
    variance m n = exactMoment m n 2 - (exactMoment m n 1)^2 := by
  simp only [variance, exact_moments_of_frontier m n 2 hn h, exact_moments_of_frontier m n 1 hn h]

theorem singleton (m : Model) : moment m 1 1 = 1 ∧ variance m 1 = 0 := by
  cases m <;> decide +kernel

theorem four_leaves :
    moment .uniform 4 1 = 12/5 ∧ variance .uniform 4 = 16/25 ∧
    moment .yule 4 1 = 8/3 ∧ variance .yule 4 = 8/9 := by
  decide +kernel

theorem four_leaf_frontier (m : Model) (c : ℕ) (hc : c ≤ 2) :
    frontier m 4 c = cdfMass m 4 c := by
  cases m <;> interval_cases c <;>
    simp [frontier, transfer, children, Finset.sum_range_succ, kernel] <;>
    decide +kernel

theorem four_leaf_slots (c : ℕ) (hc : c ≤ 2) :
    slots c 4 1 3 = cdfMass .uniform 4 c := by
  interval_cases c <;> decide +kernel

theorem skeleton_limit (t : ℕ → Tree) (ht : ∀ m, (t m).leaves = m+1)
    (h : Filter.Tendsto (fun m : ℕ => (width true (t m) : ℝ) *
      Real.sqrt (4 * Real.pi * Real.log m) / m) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m : ℕ => (width false (t m) : ℝ) *
      Real.sqrt (Real.pi * Real.log m) / m) Filter.atTop (nhds 1) := by
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
  have ht' : 2 ≤ (t m).leaves := by rw [ht]; omega
  have hfour : Real.sqrt 4 = 2 := by norm_num
  rw [all_width (t m) ht', Nat.cast_mul, Nat.cast_ofNat, mul_assoc (4 : ℝ),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), hfour]
  congr 1
  ring

end WidthProfiles
