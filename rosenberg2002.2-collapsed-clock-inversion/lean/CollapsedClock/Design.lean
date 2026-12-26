import CollapsedClock.Inverse

namespace CollapsedClock

theorem outgroup_scalar_law (x y : ℝ) :
    outgroup x y = ⟨1 - outgroupCoord x y / 9,
      outgroupCoord x y / 18, outgroupCoord x y / 18⟩ := by
  ext <;> dsimp [outgroup, outgroupCoord] <;> ring

theorem outgroup_fibre_iff {w y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Interior (outgroupX w y) y ↔ outgroupFibre w y := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy0
  constructor
  · rintro ⟨hx0, hx1, _, _⟩
    have h0 := (lt_div_iff₀ hy2).mp hx0
    have h1 := (div_lt_iff₀ hy2).mp hx1
    exact ⟨hy0, hy1, by dsimp [outgroupX] at h0; linarith,
      by dsimp [outgroupX] at h1; linarith⟩
  · rintro ⟨_, _, hw0, hw1⟩
    refine ⟨?_, ?_, hy0, hy1⟩
    · exact div_pos (sub_pos.mpr hw0) hy2
    · exact (div_lt_iff₀ hy2).mpr (by linarith)

theorem outgroup_fibre_exact {w y : ℝ} (hy0 : 0 < y) :
    outgroupCoord (outgroupX w y) y = w ∧
    ∀ x : ℝ, outgroupCoord x y = w → x = outgroupX w y := by
  constructor
  · dsimp [outgroupCoord, outgroupX]
    field_simp [ne_of_gt hy0]
    <;> ring
  · intro x hx
    apply (eq_div_iff (pow_ne_zero 2 (ne_of_gt hy0))).mpr
    dsimp [outgroupCoord] at hx
    linarith

theorem outgroup_positive_fibre {x y w : ℝ} :
    (Interior x y ∧ outgroupCoord x y = w) ↔
    (outgroupFibre w y ∧ x = outgroupX w y) := by
  constructor
  · rintro ⟨h, hw⟩
    have hx := (outgroup_fibre_exact h.2.2.1).2 x hw
    refine ⟨?_, hx⟩
    apply (outgroup_fibre_iff h.2.2.1 h.2.2.2).mp
    simpa [← hx] using h
  · rintro ⟨hf, rfl⟩
    exact ⟨(outgroup_fibre_iff hf.1 hf.2.1).mpr hf,
      (outgroup_fibre_exact hf.1).1⟩

theorem outgroup_fibre_open (w : ℝ) : IsOpen {y : ℝ | outgroupFibre w y} := by
  change IsOpen ({y : ℝ | 0 < y} ∩ ({y : ℝ | y < 1} ∩
    ({y : ℝ | 6 * y < w} ∩ {y : ℝ | w < 6 * y + y ^ 2})))
  exact (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt continuous_id continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt continuous_const (by fun_prop))))

theorem outgroup_interval_fibre {x y : ℝ} (h : Interior x y) :
    ∃ l r : ℝ, l < y ∧ y < r ∧ ∀ z : ℝ, l < z → z < r →
      Interior (outgroupX (outgroupCoord x y) z) z ∧
      outgroup (outgroupX (outgroupCoord x y) z) z = outgroup x y := by
  have hf := (outgroup_positive_fibre.mp ⟨h, rfl⟩).1
  obtain ⟨l, r, hyr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((outgroup_fibre_open (outgroupCoord x y)).mem_nhds hf)
  refine ⟨l, r, hyr.1, hyr.2, ?_⟩
  intro z hlz hzr
  have hfz := hsub ⟨hlz, hzr⟩
  refine ⟨(outgroup_fibre_iff hfz.1 hfz.2.1).mpr hfz, ?_⟩
  rw [outgroup_scalar_law, outgroup_scalar_law, (outgroup_fibre_exact hfz.1).1]

theorem outgroup_ambiguity :
    Interior (1 / 2 : ℝ) (1 / 2) ∧
    Interior (1850 / 2401 : ℝ) (49 / 100) ∧
    outgroup (1 / 2) (1 / 2) = outgroup (1850 / 2401) (49 / 100) ∧
    (1 / 2 : ℝ) ≠ 1850 / 2401 := by
  refine ⟨by norm_num [Interior], by norm_num [Interior], ?_, by norm_num⟩
  ext <;> norm_num [outgroup]

theorem sister_identifies : IdentifiesTwo sister := by
  intro x y x' y' h h' hp
  apply collapsed_law_injective
    ⟨h.1, le_of_lt h.2.1, h.2.2.1, le_of_lt h.2.2.2⟩
    ⟨h'.1, le_of_lt h'.2.1, h'.2.2.1, le_of_lt h'.2.2.2⟩
  simpa only [first_event_law] using hp

theorem swap_involution (p : Law) : swapSisters (swapSisters p) = p := by
  cases p
  rfl

theorem other_sister_identifies :
    IdentifiesTwo (fun x y => swapSisters (sister x y)) := by
  intro x y x' y' h h' hp
  apply sister_identifies h h'
  have hh := congrArg swapSisters hp
  simpa only [swap_involution] using hh

theorem outgroup_not_identifies : ¬IdentifiesTwo outgroup := by
  intro h
  obtain ⟨h1, h2, heq, hne⟩ := outgroup_ambiguity
  exact hne (h h1 h2 heq).1

theorem single_not_identifies : ¬IdentifiesTwo (fun (_ : ℝ) y => single y) := by
  intro h
  have h1 : Interior (1 / 2 : ℝ) (1 / 2) := by norm_num [Interior]
  have h2 : Interior (1 / 3 : ℝ) (1 / 2) := by norm_num [Interior]
  have heq := (h h1 h2 rfl).1
  norm_num at heq

theorem small_allocations {r s q : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hq : 1 ≤ q) (hn : r + s + q ≤ 4) :
    (r = 1 ∧ s = 1 ∧ q = 1) ∨ (r = 2 ∧ s = 1 ∧ q = 1) ∨
    (r = 1 ∧ s = 2 ∧ q = 1) ∨ (r = 1 ∧ s = 1 ∧ q = 2) := by
  omega

theorem minimum_sampling_classification {r s q : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hq : 1 ≤ q) (hn : r + s + q ≤ 4) :
    IdentifiesTwo (allocationLaw r s q) ↔ r ≠ s := by
  rcases small_allocations hr hs hq hn with h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [allocationLaw, show ¬(1 : ℕ) = 2 by omega, if_false]
    simp only [ne_eq, not_true_eq_false, iff_false]
    exact single_not_identifies
  · rcases h with ⟨rfl, rfl, rfl⟩
    simpa [allocationLaw] using sister_identifies
  · rcases h with ⟨rfl, rfl, rfl⟩
    simpa [allocationLaw] using other_sister_identifies
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [allocationLaw, show ¬(1 : ℕ) = 2 by omega, if_false,
      show (2 : ℕ) = 2 by rfl, if_true]
    simp only [ne_eq, not_true_eq_false, iff_false]
    exact outgroup_not_identifies

end CollapsedClock
