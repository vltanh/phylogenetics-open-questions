import UMDCBias.FiveParameters

/-! Complete expected-UMDC minimizers on all rooted five-taxon topologies.
    The classical split-greedy boundary is reused with explicit attribution. -/
namespace UMDCBias
open scoped BigOperators

lemma pair_max_iff_pseudo_min (w : Fin 15 → ℝ) (i : Fin 15) :
    (∀ j : Fin 15, fivePairWeight w j ≤ fivePairWeight w i) ↔
      ∀ j : Fin 15, fiveExpected w (fivePseudo i) ≤ fiveExpected w (fivePseudo j) := by
  constructor <;> intro h j
  · have hj := h j
    rw [five_pseudo_expected, five_pseudo_expected]
    linarith
  · have hj := h j
    rw [five_pseudo_expected, five_pseudo_expected] at hj
    linarith

/-- These are exactly the two rooted topologies in the parameter classification. -/
theorem five_selected_names : fivePseudo 0 = fiveP ∧
    fivePseudo 2 = coreP (.leaf 0) (.leaf 1) (.leaf 4) (.leaf 2) (.leaf 3) := by
  decide

/-- The truth is the unique global rooted minimizer for a pseudocaterpillar
    species law, up to child order, throughout the positive finite parameter cube. -/
theorem five_pseudocaterpillar_minimizer {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer (lawP X Y Z) s ↔ s.canonical = fivePseudo 0 := by
  rw [five_full_support_minimizers (lawP X Y Z)
    (lawP_positive hX hX1 hY hY1 hZ hZ1) s hs full]
  constructor
  · rintro ⟨i, hi, hmax⟩
    have hmin := (pair_max_iff_pseudo_min (lawP X Y Z) i).mp hmax
    by_cases h : i = 0
    · simpa [h] using hi
    · have hg := five_P_other_gap hX hX1 hY hY1 hZ hZ1 i h
      have hm := hmin 0
      linarith
  · intro hi
    refine ⟨0, hi, (pair_max_iff_pseudo_min (lawP X Y Z) 0).mpr ?_⟩
    intro j
    by_cases h : j = 0
    · subst j; exact le_refl _
    · exact (five_P_other_gap hX hX1 hY hY1 hZ hZ1 j h).le

/-- A balanced law always uniquely selects the same-unrooted pseudocaterpillar. -/
theorem five_balanced_minimizer {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer (lawB X Y Z) s ↔ s.canonical = fivePseudo 0 := by
  rw [five_full_support_minimizers (lawB X Y Z)
    (lawB_positive hX hX1 hY hY1 hZ hZ1) s hs full]
  constructor
  · rintro ⟨i, hi, hmax⟩
    have hmin := (pair_max_iff_pseudo_min (lawB X Y Z) i).mp hmax
    by_cases h : i = 0
    · simpa [h] using hi
    · have hg := five_B_other_gap hX hX1 hY hY1 hZ hZ1 i h
      have hm := hmin 0
      linarith
  · intro hi
    refine ⟨0, hi, (pair_max_iff_pseudo_min (lawB X Y Z) 0).mpr ?_⟩
    intro j
    by_cases h : j = 0
    · subst j; exact le_refl _
    · exact (five_B_other_gap hX hX1 hY hY1 hZ hZ1 j h).le

/-- Both directions, including the exact boundary tie, for arbitrary valid full
    rooted candidates. The only minimizers are P0/P1 as selected by F's sign. -/
theorem five_caterpillar_minimizers {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer (lawC X Y Z) s ↔
      (s.canonical = fivePseudo 0 ∧ 0 ≤ fiveBoundary X Y Z) ∨
      (s.canonical = fivePseudo 2 ∧ fiveBoundary X Y Z ≤ 0) := by
  rw [five_full_support_minimizers (lawC X Y Z)
    (lawC_positive hX hX1 hY hY1 hZ hZ1) s hs full]
  have hboundary := five_boundary_identity X Y Z
  constructor
  · rintro ⟨i, hi, hmax⟩
    have hmin := (pair_max_iff_pseudo_min (lawC X Y Z) i).mp hmax
    by_cases hi0 : i = 0
    · left
      refine ⟨by simpa [hi0] using hi, ?_⟩
      have hm := hmin 2
      rw [hi0] at hm
      linarith
    by_cases hi2 : i = 2
    · right
      refine ⟨by simpa [hi2] using hi, ?_⟩
      have hm := hmin 0
      rw [hi2] at hm
      linarith
    have hg := five_C_other_gap hX hX1 hY hY1 hZ hZ1 i hi0 hi2
    have hm := le_min (hmin 0) (hmin 2)
    linarith
  · rintro (⟨hi, hF⟩ | ⟨hi, hF⟩)
    · refine ⟨0, hi, (pair_max_iff_pseudo_min (lawC X Y Z) 0).mpr ?_⟩
      have horder : fiveExpected (lawC X Y Z) (fivePseudo 0) ≤
          fiveExpected (lawC X Y Z) (fivePseudo 2) := by linarith
      intro j
      by_cases hj0 : j = 0
      · subst j; exact le_refl _
      by_cases hj2 : j = 2
      · simpa [hj2] using horder
      have hg := five_C_other_gap hX hX1 hY hY1 hZ hZ1 j hj0 hj2
      rw [min_eq_left horder] at hg
      exact hg.le
    · refine ⟨2, hi, (pair_max_iff_pseudo_min (lawC X Y Z) 2).mpr ?_⟩
      have horder : fiveExpected (lawC X Y Z) (fivePseudo 2) ≤
          fiveExpected (lawC X Y Z) (fivePseudo 0) := by linarith
      intro j
      by_cases hj0 : j = 0
      · simpa [hj0] using horder
      by_cases hj2 : j = 2
      · subst j; exact le_refl _
      have hg := five_C_other_gap hX hX1 hY hY1 hZ hZ1 j hj0 hj2
      rw [min_eq_right horder] at hg
      exact hg.le

end UMDCBias
