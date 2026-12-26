import BentLikelihood.Profiles

noncomputable section
open Set
namespace BentLikelihood

theorem signed_mass_equal_abs (δ d : ℝ) :
    signedMass δ 0 d = branchMass δ 0 |d| := by
  by_cases hd : 0 ≤ d
  · simp [signedMass, hd, abs_of_nonneg hd]
  · simp [signedMass, hd, abs_of_neg (lt_of_not_ge hd)]

theorem signed_mass_swap (δ q d : ℝ) : signedMass δ (-q) (-d) = signedMass δ q d := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hd' : 0 ≤ -d := by linarith
    simp [signedMass, hd', not_le.mpr hd]
  · subst d
    simp [signedMass, mass_zero]
  · have hd' : ¬ 0 ≤ -d := by linarith
    simp [signedMass, hd', hd.le]

theorem equal_weight_minimizers {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d, 0 < d ∧ ∀ x,
      IsMinOn (signedMass δ 0) univ x ↔ x = d ∨ x = -d := by
  obtain ⟨d, hd, hmin, hval⟩ := branch_positive_min hδ.le hδ'
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) (by linarith)
  have hstrict : StrictConvexOn ℝ (Ici 0) (branchMass δ 0) :=
    (mass_strictConvex (δ := δ) (by norm_num : (0 : ℝ) < 1)).subset
      (subset_univ _) (convex_Ici 0)
  have hglobal : IsMinOn (signedMass δ 0) univ d := by
    intro x hx
    change signedMass δ 0 d ≤ signedMass δ 0 x
    rw [signed_mass_equal_abs, signed_mass_equal_abs, abs_of_pos hd]
    exact hmin (abs_nonneg x)
  refine ⟨d, hd, ?_⟩
  intro x
  constructor
  · intro hx
    have hx' : IsMinOn (branchMass δ 0) (Ici 0) |x| := by
      intro y hy
      change 0 ≤ y at hy
      have h := hx (mem_univ y)
      change signedMass δ 0 x ≤ signedMass δ 0 y at h
      change branchMass δ 0 |x| ≤ branchMass δ 0 y
      rwa [signed_mass_equal_abs, signed_mass_equal_abs, abs_of_nonneg hy] at h
    have habs : |x| = d := hstrict.eq_of_isMinOn hx' hmin (abs_nonneg x) hd.le
    by_cases hxn : 0 ≤ x
    · exact Or.inl (by simpa [abs_of_nonneg hxn] using habs)
    · right
      rw [abs_of_neg (lt_of_not_ge hxn)] at habs
      linarith
  · rintro (rfl | rfl)
    · exact hglobal
    · intro x hx
      have hh := hglobal hx
      simpa only [signed_mass_equal_abs, abs_neg] using hh

theorem heavier_endpoint_unique {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : 0 < q) (hq' : q < 1) :
    ∃ d, 0 < d ∧ ∀ x, IsMinOn (signedMass δ q) univ x ↔ x = d := by
  obtain ⟨d, hd, hmin, hval⟩ := branch_positive_min hδ hδ'
    (by linarith : -1 < q) hq' (by linarith)
  have hstrict : StrictConvexOn ℝ (Ici 0) (branchMass δ q) :=
    (mass_strictConvex (δ := δ) hq').subset (subset_univ _) (convex_Ici 0)
  have hnegative : ∀ x < 0, branchMass δ q d < signedMass δ q x := by
    intro x hx
    have hx' : 0 < -x := by linarith
    have h := (hmin hx'.le).trans_lt (orientation_strict hq hx')
    simpa only [signedMass, if_neg (not_le.mpr hx)] using h
  have hglobal : IsMinOn (signedMass δ q) univ d := by
    intro x hx
    change signedMass δ q d ≤ signedMass δ q x
    simp only [signedMass, if_pos hd.le]
    split_ifs with hxn
    · exact hmin hxn
    · have h := hnegative x (lt_of_not_ge hxn)
      simpa only [signedMass, if_neg hxn] using h.le
  refine ⟨d, hd, ?_⟩
  intro x
  constructor
  · intro hx
    have hxn : 0 ≤ x := by
      by_contra h
      have hbad := hx (mem_univ d)
      have hstrict' := hnegative x (lt_of_not_ge h)
      change signedMass δ q x ≤ signedMass δ q d at hbad
      rw [show signedMass δ q d = branchMass δ q d from if_pos hd.le] at hbad
      exact hstrict'.not_ge hbad
    have hx' : IsMinOn (branchMass δ q) (Ici 0) x := by
      intro y hy
      change 0 ≤ y at hy
      have h := hx (mem_univ y)
      change signedMass δ q x ≤ signedMass δ q y at h
      change branchMass δ q x ≤ branchMass δ q y
      simpa only [signedMass, if_pos hxn, if_pos hy] using h
    exact hstrict.eq_of_isMinOn hx' hmin hxn hd.le
  · rintro rfl
    exact hglobal

theorem ordinary_equal_weights_unique :
    ∀ x, IsMinOn (signedMass 0 0) univ x ↔ x = 0 := by
  have hmin : IsMinOn (branchMass 0 0) (Ici 0) 0 :=
    (branch_zero_min_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hstrict : StrictConvexOn ℝ (Ici 0) (branchMass 0 0) :=
    (mass_strictConvex (δ := 0) (by norm_num : (0 : ℝ) < 1)).subset
      (subset_univ _) (convex_Ici 0)
  intro x
  constructor
  · intro hx
    have hx' : IsMinOn (branchMass 0 0) (Ici 0) |x| := by
      intro y hy
      change 0 ≤ y at hy
      have h := hx (mem_univ y)
      change signedMass 0 0 x ≤ signedMass 0 0 y at h
      change branchMass 0 0 |x| ≤ branchMass 0 0 y
      simpa only [signed_mass_equal_abs, abs_of_nonneg hy] using h
    have h := hstrict.eq_of_isMinOn hx' hmin (abs_nonneg x) (by simp)
    exact abs_eq_zero.mp h
  · rintro rfl y hy
    change signedMass 0 0 0 ≤ signedMass 0 0 y
    rw [signed_mass_equal_abs, signed_mass_equal_abs, abs_zero]
    exact hmin (abs_nonneg y)

theorem equal_weight_complete {κ δ : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d m, 0 < d ∧ ∀ d' m', LikelihoodOptimal κ 0 m' d' ↔
      m' = m ∧ (d' = d ∨ d' = -d) := by
  obtain ⟨d, hd, hclass⟩ := equal_weight_minimizers hδ hδ'
  refine ⟨d, -Real.log (branchMass δ 0 d), hd, ?_⟩
  intro d' m'
  rw [likelihood_optimal_iff hκ hrel, hclass]
  constructor
  · rintro ⟨hbranch, hm⟩
    refine ⟨?_, hbranch⟩
    rw [hm, signed_mass_equal_abs]
    rcases hbranch with rfl | rfl <;> simp [abs_of_pos hd]
  · rintro ⟨hm, hbranch⟩
    refine ⟨hbranch, ?_⟩
    rw [hm, signed_mass_equal_abs]
    rcases hbranch with rfl | rfl <;> simp [abs_of_pos hd]

theorem source_nonunique : ∃ m d : ℝ, 0 < d ∧
    LikelihoodOptimal 2 0 m d ∧ LikelihoodOptimal 2 0 m (-d) ∧ d ≠ -d := by
  obtain ⟨d, m, hd, h⟩ := equal_weight_complete (κ := 2) (δ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨m, d, hd, (h d m).mpr ⟨rfl, Or.inl rfl⟩,
    (h (-d) m).mpr ⟨rfl, Or.inr rfl⟩, ?_⟩
  linarith

theorem positive_arm_densities_differ {δ q m d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    Real.exp (envelopeMinus δ q m d t) < Real.exp (envelopePlus δ q m d t) := by
  apply Real.exp_lt_exp.mpr
  unfold envelopeMinus envelopePlus slopeMinus slopePlus
  nlinarith [mul_pos hd ht]

end BentLikelihood
