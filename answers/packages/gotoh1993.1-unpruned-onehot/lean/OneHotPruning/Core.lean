import OneHotPruning.Defs

namespace OneHotPruning

variable {α : Type*} [DecidableEq α]

private theorem counts_nonneg (s : Signature α) : 0 ≤ loCount s ∧ 0 ≤ hiCount s := by
  unfold loCount hiCount
  constructor <;> positivity

private theorem eq_of_subsets_sum {s r : Signature α}
    (hl : r.lo ⊆ s.lo) (hr : r.hi ⊆ s.hi)
    (hs : loCount s + hiCount s ≤ loCount r + hiCount r) : s = r := by
  have hlc := Finset.card_le_card hl
  have hrc := Finset.card_le_card hr
  have hsum : s.lo.card + s.hi.card ≤ r.lo.card + r.hi.card := by
    dsimp [loCount, hiCount] at hs
    exact_mod_cast hs
  apply Signature.ext
  · exact (Finset.eq_of_subset_of_card_le hl (by omega)).symm
  · exact (Finset.eq_of_subset_of_card_le hr (by omega)).symm

/-- Every distinct signature passes criterion 1 against any minimum-D reference. -/
theorem criterionD {s r : Signature α} {K δ : ℚ}
    (hδ : 0 < δ) (hmin : dScore K δ r ≤ dScore K δ s) : passD s r := by
  classical
  by_cases heq : s = r
  · exact Or.inl heq
  right
  rintro ⟨hl, hr⟩
  apply heq
  apply eq_of_subsets_sum hl hr
  dsimp [dScore] at hmin
  nlinarith

/-- Every distinct signature passes criterion 2 against any minimum-E reference. -/
theorem criterionE {s r : Signature α} {K δ v : ℚ}
    (hδ : 0 < δ) (hv : δ < v)
    (hmin : eScore K δ v r ≤ eScore K δ v s) : passE s r := by
  classical
  by_cases heq : s = r
  · exact Or.inl heq
  right
  rintro ⟨hl, hr⟩
  have hlc : loCount s ≤ loCount r := by
    dsimp [loCount, hiCount]
    exact_mod_cast Finset.card_le_card hl
  have hrc : hiCount r ≤ hiCount s := by
    dsimp [loCount, hiCount]
    exact_mod_cast Finset.card_le_card hr
  have hp : 0 ≤ (v - δ) * (loCount r - loCount s) := mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ δ * (hiCount s - hiCount r) := mul_nonneg hδ.le (by linarith)
  have hzero : (v - δ) * (loCount r - loCount s) +
      δ * (hiCount s - hiCount r) = 0 := by
    dsimp [eScore, dScore] at hmin
    nlinarith
  have hlEq : loCount s = loCount r := by nlinarith
  have hrEq : hiCount s = hiCount r := by nlinarith
  apply heq
  apply Signature.ext
  · apply Finset.eq_of_subset_of_card_le hl
    dsimp [loCount, hiCount] at hlEq hrEq
    exact_mod_cast hlEq.symm.le
  · symm
    apply Finset.eq_of_subset_of_card_le hr
    dsimp [loCount, hiCount] at hlEq hrEq
    exact_mod_cast hrEq.le

/-- Every distinct signature passes criterion 3 against any minimum-F reference. -/
theorem criterionF {s r : Signature α} {K δ v : ℚ}
    (hδ : 0 < δ) (hv : δ < v)
    (hmin : fScore K δ v r ≤ fScore K δ v s) : passF s r := by
  classical
  by_cases heq : s = r
  · exact Or.inl heq
  right
  rintro ⟨hl, hr⟩
  have hlc : loCount r ≤ loCount s := by
    dsimp [loCount, hiCount]
    exact_mod_cast Finset.card_le_card hl
  have hrc : hiCount s ≤ hiCount r := by
    dsimp [loCount, hiCount]
    exact_mod_cast Finset.card_le_card hr
  have hp : 0 ≤ δ * (loCount s - loCount r) := mul_nonneg hδ.le (by linarith)
  have hq : 0 ≤ (v - δ) * (hiCount r - hiCount s) := mul_nonneg (by linarith) (by linarith)
  have hzero : δ * (loCount s - loCount r) +
      (v - δ) * (hiCount r - hiCount s) = 0 := by
    dsimp [fScore, dScore] at hmin
    nlinarith
  have hlEq : loCount s = loCount r := by nlinarith
  have hrEq : hiCount s = hiCount r := by nlinarith
  apply heq
  apply Signature.ext
  · symm
    apply Finset.eq_of_subset_of_card_le hl
    dsimp [loCount, hiCount] at hlEq hrEq
    exact_mod_cast hlEq.le
  · apply Finset.eq_of_subset_of_card_le hr
    dsimp [loCount, hiCount] at hlEq hrEq
    exact_mod_cast hrEq.symm.le

/-- Criterion 4 cannot reject a signature even if its reference is not a minimum. -/
theorem criterionG {s r : Signature α} {K δ v : ℚ}
    (hδ : 0 < δ) (hv : δ < v)
    (hr : 0 < loCount r + hiCount r) : passG K δ v s r := by
  right
  have hs := counts_nonneg s
  have hp : 0 < (v - δ) * (loCount r + hiCount r) := mul_pos (by linarith) hr
  have hq : 0 ≤ δ * (loCount s + hiCount s) := mul_nonneg hδ.le (by linarith)
  dsimp [dScore, gScore]
  nlinarith

theorem count_pos_of_covers [Nonempty α] {s : Signature α} (h : covers s) :
    0 < loCount s + hiCount s := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  have hn := counts_nonneg s
  rcases h a with hl | hr
  · have hc : 0 < loCount s := by
      dsimp [loCount, hiCount]
      exact_mod_cast Finset.card_pos.mpr ⟨a, hl⟩
    linarith
  · have hc : 0 < hiCount s := by
      dsimp [loCount, hiCount]
      exact_mod_cast Finset.card_pos.mpr ⟨a, hr⟩
    linarith

/-- A full pass, in any candidate subset and with arbitrary tied minima, is the identity. -/
theorem suite_identity [Nonempty α] (S : Finset (Signature α))
    (K δ v : ℚ) (rd re rf rg : Signature α)
    (hδ : 0 < δ) (hv : δ < v)
    (hd : ∀ s ∈ S, dScore K δ rd ≤ dScore K δ s)
    (he : ∀ s ∈ S, eScore K δ v re ≤ eScore K δ v s)
    (hf : ∀ s ∈ S, fScore K δ v rf ≤ fScore K δ v s)
    (hg : covers rg) : suite S K δ v rd re rf rg = S := by
  classical
  apply Finset.ext
  intro s
  simp only [suite, Finset.mem_filter]
  constructor
  · exact fun h => h.1
  · intro hs
    exact ⟨hs, criterionD hδ (hd s hs), criterionE hδ hv (he s hs),
      criterionF hδ hv (hf s hs), criterionG hδ hv (count_pos_of_covers hg)⟩

/-- The sum of losses is the literal Boolean-union count in the published
dominance inequality whenever the target is an actual comparison signature. -/
theorem losses_union {r s : Signature α} (hs : covers s) :
    losses r s = (((r.lo \ s.lo) ∪ (r.hi \ s.hi)).card : ℚ) := by
  classical
  have hd : Disjoint (r.lo \ s.lo) (r.hi \ s.hi) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact (hs a).elim ha.2 hb.2
  simp [losses, Finset.card_union_of_disjoint hd]

/-- The same open score interval defeats even pairwise dominance pruning.
No minimum-reference or tie-breaking assumption is needed. -/
theorem dominance_only_self {s r : Signature α} {K δ v : ℚ}
    (hδ : 0 < δ) (hv : δ < v)
    (hdom : dominates K δ v r s) : s = r := by
  classical
  have hcl : (r.lo.card : ℚ) ≤ ((r.lo \ s.lo).card : ℚ) + s.lo.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := r.lo) (t := s.lo))
  have hch : (r.hi.card : ℚ) ≤ ((r.hi \ s.hi).card : ℚ) + s.hi.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := r.hi) (t := s.hi))
  have hbound : loCount r + hiCount r - (loCount s + hiCount s) ≤ losses r s := by
    dsimp [loCount, hiCount, losses]
    linarith
  have hnonneg : 0 ≤ losses r s := by unfold losses; positivity
  have hweighted := mul_le_mul_of_nonneg_left hbound hδ.le
  have hzero : losses r s = 0 := by
    dsimp [dominates, dScore] at hdom
    have hproduct : 0 ≤ (v - δ) * losses r s := mul_nonneg (by linarith) hnonneg
    nlinarith
  have hcards : (r.lo \ s.lo).card + (r.hi \ s.hi).card = 0 := by
    have hzero' := hzero
    dsimp [losses] at hzero'
    exact_mod_cast hzero'
  have hlo : r.lo ⊆ s.lo := by
    intro a ha
    by_contra hnot
    have hpos := Finset.card_pos.mpr (show (r.lo \ s.lo).Nonempty from
      ⟨a, Finset.mem_sdiff.mpr ⟨ha, hnot⟩⟩)
    omega
  have hhi : r.hi ⊆ s.hi := by
    intro a ha
    by_contra hnot
    have hpos := Finset.card_pos.mpr (show (r.hi \ s.hi).Nonempty from
      ⟨a, Finset.mem_sdiff.mpr ⟨ha, hnot⟩⟩)
    omega
  apply eq_of_subsets_sum hlo hhi
  dsimp [dominates, dScore] at hdom
  rw [hzero] at hdom
  nlinarith

end OneHotPruning
