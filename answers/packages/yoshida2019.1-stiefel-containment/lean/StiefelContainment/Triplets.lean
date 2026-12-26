import StiefelContainment.RankTwo

namespace StiefelContainment

theorem twoMax_pair_max {a b c : ℝ} (h : TwoMax a b c) :
    max a b = max a c ∧ max a b = max b c := by
  constructor
  · exact le_antisymm (max_le (le_max_left _ _) h.2.1)
      (max_le (le_max_left _ _) h.2.2)
  · exact le_antisymm (max_le h.1 (le_max_left _ _))
      (max_le (le_max_right _ _) h.2.2)

theorem minorPair_eq_top {a₀ a₁ b₀ b₁ : ℝ}
    (h₀₁ : ¬(a₀ < a₁ ∧ b₀ < b₁)) (h₁₀ : ¬(a₁ < a₀ ∧ b₁ < b₀)) :
    minorPair a₀ a₁ b₀ b₁ = max a₀ a₁ + max b₀ b₁ := by
  rcases lt_trichotomy a₀ a₁ with ha | rfl | ha
  · have hb : b₁ ≤ b₀ := le_of_not_gt (fun hb ↦ h₀₁ ⟨ha, hb⟩)
    have hc : a₀ + b₁ ≤ a₁ + b₀ := by linarith
    simp only [minorPair, max_eq_right ha.le, max_eq_left hb, max_eq_right hc]
  · simp only [minorPair, max_self, ← add_max, max_comm]
  · have hb : b₀ ≤ b₁ := le_of_not_gt (fun hb ↦ h₁₀ ⟨ha, hb⟩)
    have hc : a₁ + b₀ ≤ a₀ + b₁ := by linarith
    simp only [minorPair, max_eq_left ha.le, max_eq_right hb, max_eq_left hc]

theorem common_increase_minor_lt {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hu : TwoMax a₀ a₁ a₂) (hv : TwoMax b₀ b₁ b₂)
    (ha : a₀ < a₁) (hb : b₀ < b₁) :
    minorPair a₀ a₁ b₀ b₁ < minorPair a₁ a₂ b₁ b₂ := by
  have hA := twoMax_others_eq_of_lt hu ha
  have hB := twoMax_others_eq_of_lt hv hb
  unfold minorPair
  rw [← hA, ← hB, max_self]
  exact max_lt_iff.mpr ⟨by linarith, by linarith⟩

theorem not_common_increase_of_equal {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hu : TwoMax a₀ a₁ a₂) (hv : TwoMax b₀ b₁ b₂)
    (heq : minorPair a₀ a₁ b₀ b₁ = minorPair a₁ a₂ b₁ b₂) :
    ¬(a₀ < a₁ ∧ b₀ < b₁) := by
  rintro ⟨ha, hb⟩
  exact (ne_of_lt (common_increase_minor_lt hu hv ha hb)) heq

/-- The local criterion includes unresolved triples, equality of coordinates,
and arbitrary real edge heights. -/
theorem equal_minors_iff_no_common_increase {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hu : TwoMax a₀ a₁ a₂) (hv : TwoMax b₀ b₁ b₂) :
    (minorPair a₀ a₁ b₀ b₁ = minorPair a₀ a₂ b₀ b₂ ∧
      minorPair a₀ a₁ b₀ b₁ = minorPair a₁ a₂ b₁ b₂) ↔
      NoCommonIncrease a₀ a₁ a₂ b₀ b₁ b₂ := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨not_common_increase_of_equal hu hv h₂, ?_, ?_, ?_, ?_, ?_⟩
    · apply not_common_increase_of_equal (twoMax_swap_last hu) (twoMax_swap_last hv)
      exact h₁.symm.trans (h₂.trans (minorPair_swap a₁ a₂ b₁ b₂).symm)
    · apply not_common_increase_of_equal (twoMax_swap_first hu) (twoMax_swap_first hv)
      exact (minorPair_swap a₀ a₁ b₀ b₁).trans h₁
    · apply not_common_increase_of_equal (twoMax_rotate hu) (twoMax_rotate hv)
      exact h₂.symm.trans (h₁.trans (minorPair_swap a₀ a₂ b₀ b₂).symm)
    · apply not_common_increase_of_equal (twoMax_rotate (twoMax_rotate hu))
        (twoMax_rotate (twoMax_rotate hv))
      exact (minorPair_swap a₀ a₂ b₀ b₂).trans h₁.symm
    · apply not_common_increase_of_equal (twoMax_swap_last (twoMax_rotate (twoMax_rotate hu)))
        (twoMax_swap_last (twoMax_rotate (twoMax_rotate hv)))
      exact (minorPair_swap a₁ a₂ b₁ b₂).trans
        (h₂.symm.trans (minorPair_swap a₀ a₁ b₀ b₁).symm)
  · rintro ⟨h₀₁, h₀₂, h₁₀, h₁₂, h₂₀, h₂₁⟩
    have hxy := minorPair_eq_top h₀₁ h₁₀
    have hxz := minorPair_eq_top h₀₂ h₂₀
    have hyz := minorPair_eq_top h₁₂ h₂₁
    obtain ⟨hU₁, hU₂⟩ := twoMax_pair_max hu
    obtain ⟨hV₁, hV₂⟩ := twoMax_pair_max hv
    constructor
    · calc
        minorPair a₀ a₁ b₀ b₁ = max a₀ a₁ + max b₀ b₁ := hxy
        _ = max a₀ a₂ + max b₀ b₂ := by rw [hU₁, hV₁]
        _ = minorPair a₀ a₂ b₀ b₂ := hxz.symm
    · calc
        minorPair a₀ a₁ b₀ b₁ = max a₀ a₁ + max b₀ b₁ := hxy
        _ = max a₁ a₂ + max b₁ b₂ := by rw [hU₂, hV₂]
        _ = minorPair a₁ a₂ b₁ b₂ := hyz.symm

theorem no_common_increase_iff_no_common_resolution {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hu : TwoMax a₀ a₁ a₂) (hv : TwoMax b₀ b₁ b₂) :
    NoCommonIncrease a₀ a₁ a₂ b₀ b₁ b₂ ↔
      ¬CommonRootedResolution a₀ a₁ a₂ b₀ b₁ b₂ := by
  constructor
  · rintro ⟨h₀₁, h₀₂, h₁₀, h₁₂, h₂₀, h₂₁⟩ (h₀ | h₁ | h₂)
    · exact h₀₁ ⟨h₀.1, h₀.2.2.1⟩
    · exact h₁₀ ⟨h₁.1, h₁.2.2.1⟩
    · exact h₂₀ ⟨h₂.1, h₂.2.2.1⟩
  · intro h
    have h₀₁ : ¬(a₀ < a₁ ∧ b₀ < b₁) := by
      rintro ⟨ha, hb⟩
      exact h (Or.inl ⟨ha, twoMax_others_eq_of_lt hu ha,
        hb, twoMax_others_eq_of_lt hv hb⟩)
    have h₁₀ : ¬(a₁ < a₀ ∧ b₁ < b₀) := by
      rintro ⟨ha, hb⟩
      exact h (Or.inr (Or.inl ⟨ha, twoMax_others_eq_of_lt (twoMax_swap_first hu) ha,
        hb, twoMax_others_eq_of_lt (twoMax_swap_first hv) hb⟩))
    have h₂₀ : ¬(a₂ < a₀ ∧ b₂ < b₀) := by
      rintro ⟨ha, hb⟩
      exact h (Or.inr (Or.inr ⟨ha,
        twoMax_others_eq_of_lt (twoMax_rotate (twoMax_rotate hu)) ha,
        hb, twoMax_others_eq_of_lt (twoMax_rotate (twoMax_rotate hv)) hb⟩))
    refine ⟨h₀₁, ?_, h₁₀, ?_, h₂₀, ?_⟩
    · rintro ⟨ha, hb⟩
      have hA := twoMax_others_eq_of_lt (twoMax_swap_last hu) ha
      have hB := twoMax_others_eq_of_lt (twoMax_swap_last hv) hb
      apply h₀₁
      exact ⟨by simpa only [← hA] using ha, by simpa only [← hB] using hb⟩
    · rintro ⟨ha, hb⟩
      have hA := twoMax_others_eq_of_lt (twoMax_rotate hu) ha
      have hB := twoMax_others_eq_of_lt (twoMax_rotate hv) hb
      apply h₁₀
      exact ⟨by simpa only [← hA] using ha, by simpa only [← hB] using hb⟩
    · rintro ⟨ha, hb⟩
      have hA := twoMax_others_eq_of_lt (twoMax_swap_last (twoMax_rotate (twoMax_rotate hu))) ha
      have hB := twoMax_others_eq_of_lt (twoMax_swap_last (twoMax_rotate (twoMax_rotate hv))) hb
      apply h₂₀
      exact ⟨by simpa only [← hA] using ha, by simpa only [← hB] using hb⟩

variable {E : Type*} [DecidableEq E]

theorem line_containment_iff_no_common_triple [Fintype E] {K : Type*}
    (C : K → Triple E) (u v : E → ℝ)
    (hu : InTripleSpace C u) (hv : InTripleSpace C v) :
    (∀ x, InStiefelLine u v x → InTripleSpace C x) ↔
      NoCommonResolvedTriple C u v := by
  rw [line_containment_iff_equal_minors C u v]
  constructor
  · intro h t
    exact (equal_minors_iff_no_common_increase (hu t) (hv t)).mp (h t)
  · intro h t
    exact (equal_minors_iff_no_common_increase (hu t) (hv t)).mpr (h t)

theorem line_containment_iff_no_common_rooted_triple [Fintype E] {K : Type*}
    (C : K → Triple E) (u v : E → ℝ)
    (hu : InTripleSpace C u) (hv : InTripleSpace C v) :
    (∀ x, InStiefelLine u v x → InTripleSpace C x) ↔
      NoCommonRootedTriple C u v := by
  rw [line_containment_iff_no_common_triple C u v hu hv]
  constructor
  · intro h t
    exact (no_common_increase_iff_no_common_resolution (hu t) (hv t)).mp (h t)
  · intro h t
    exact (no_common_increase_iff_no_common_resolution (hu t) (hv t)).mpr (h t)

theorem rank_one_iff_translate (u x : E → ℝ) (i₀ : E) :
    InStiefelPoint u x ↔ ∃ c : ℝ, ∀ i, x i = u i + c := by
  constructor
  · intro h
    refine ⟨x i₀ - u i₀, ?_⟩
    intro i
    have := h i i₀
    linarith
  · rintro ⟨c, h⟩ i j
    rw [h i, h j]
    ring

theorem rank_one_containment {K : Type*} (C : K → Triple E) (u : E → ℝ)
    (hu : InTripleSpace C u) :
    ∀ x, InStiefelPoint u x → InTripleSpace C x := by
  intro x hx t
  obtain ⟨c, hc⟩ := (rank_one_iff_translate u x (C t).first).mp hx
  have h := (twoMax_add_left_iff c (u (C t).first) (u (C t).second) (u (C t).third)).mpr
    (hu t)
  simpa only [SatisfiesTriple, hc, add_comm] using h

theorem triple_space_translate_iff {K : Type*} (C : K → Triple E)
    (x : E → ℝ) (c : ℝ) :
    InTripleSpace C (fun i ↦ x i + c) ↔ InTripleSpace C x := by
  constructor
  · intro h t
    have ht := h t
    exact (twoMax_add_left_iff c _ _ _).mp (by
      simpa only [SatisfiesTriple, add_comm] using ht)
  · intro h t
    have ht := (twoMax_add_left_iff c _ _ _).mpr (h t)
    simpa only [SatisfiesTriple, add_comm] using ht

theorem positive_cofactor_obstruction {r : ℕ} {q : Finset E → ℝ}
    (hq : FinitePlucker r q) (S : Finset E) (hS : S.card + 1 = r)
    {B : ℝ} (hB : MinorBound r q B) (T : Triple E)
    (h₁ : T.first ∈ S) (h₂ : T.second ∈ S) (h₃ : T.third ∉ S) :
    (∀ i, 0 < cofactorPoint q S B i + (3 * B + 2)) ∧
    InLinearSpace r q (fun i ↦ cofactorPoint q S B i + (3 * B + 2)) ∧
    cofactorPoint q S B T.first + (3 * B + 2) = 1 ∧
    cofactorPoint q S B T.second + (3 * B + 2) = 1 ∧
    2 ≤ cofactorPoint q S B T.third + (3 * B + 2) ∧
    ¬SatisfiesTriple T (fun i ↦ cofactorPoint q S B i + (3 * B + 2)) := by
  refine ⟨?_, linear_space_translate (cofactor_in_linear_space hq S hS hB) _, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simp only [cofactorPoint, if_pos hi]
      linarith
    · have hc : (insert i S).card = r := by
        rw [Finset.card_insert_of_notMem hi]
        exact hS
      have hb := (abs_le.mp (hB.2 _ hc)).1
      have hb0 := hB.1
      simp only [cofactorPoint, if_neg hi]
      linarith
  · simp only [cofactorPoint, if_pos h₁]
    ring
  · simp only [cofactorPoint, if_pos h₂]
    ring
  · have hc : (insert T.third S).card = r := by
      rw [Finset.card_insert_of_notMem h₃]
      exact hS
    have hb := (abs_le.mp (hB.2 _ hc)).1
    have hb0 := hB.1
    simp only [cofactorPoint, if_neg h₃]
    linarith
  · intro hx
    apply cofactor_violates_triple S hS hB T h₁ h₂ h₃
    exact (twoMax_add_left_iff (3 * B + 2) _ _ _).mp (by
      simpa only [SatisfiesTriple, add_comm] using hx)

end StiefelContainment
