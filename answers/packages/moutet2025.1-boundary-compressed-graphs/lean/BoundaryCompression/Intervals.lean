import BoundaryCompression.Defs

namespace BoundaryCompression

theorem lift_le_iff (f : ℕ → ℕ) (hf : StrictMono f) (a b : ℕ) :
    f a ≤ f b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hn
    have hba : b < a := by omega
    have := hf hba
    omega
  · intro h
    exact hf.monotone h

theorem lift_lt_iff (f : ℕ → ℕ) (hf : StrictMono f) (a b : ℕ) :
    f a < f b ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    have hba : b ≤ a := by omega
    have := hf.monotone hba
    omega
  · intro h
    exact hf h

theorem lift_max (f : ℕ → ℕ) (hf : StrictMono f) (a b : ℕ) :
    f (max a b) = max (f a) (f b) := by
  rcases le_total a b with h | h
  · simp only [max_eq_right h, max_eq_right (hf.monotone h)]
  · simp only [max_eq_left h, max_eq_left (hf.monotone h)]

theorem lift_min (f : ℕ → ℕ) (hf : StrictMono f) (a b : ℕ) :
    f (min a b) = min (f a) (f b) := by
  rcases le_total a b with h | h
  · simp only [min_eq_left h, min_eq_left (hf.monotone h)]
  · simp only [min_eq_right h, min_eq_right (hf.monotone h)]

theorem span_inter_lift (f : ℕ → ℕ) (hf : StrictMono f) (s t : Span) :
    (s.inter t).lift f = (s.lift f).inter (t.lift f) := by
  cases s
  cases t
  simp only [Span.inter, Span.lift, lift_max f hf, lift_min f hf]

theorem span_lift_eq_iff (f : ℕ → ℕ) (hf : StrictMono f) (s t : Span) :
    s.lift f = t.lift f ↔ s = t := by
  constructor
  · intro h
    have hlo := hf.injective (congrArg Span.lo h)
    have hhi := hf.injective (congrArg Span.hi h)
    cases s
    cases t
    simp only [Span.lift, Span.mk.injEq] at h hlo hhi ⊢
    exact ⟨hlo, hhi⟩
  · rintro rfl
    rfl

theorem span_subset_lift_iff (f : ℕ → ℕ) (hf : StrictMono f) (s t : Span) :
    (s.lift f).subset (t.lift f) ↔ s.subset t := by
  exact and_congr (lift_le_iff f hf t.lo s.lo) (lift_le_iff f hf s.hi t.hi)

theorem span_nonempty_lift_iff (f : ℕ → ℕ) (hf : StrictMono f) (s : Span) :
    (s.lift f).nonempty ↔ s.nonempty := by
  exact lift_lt_iff f hf s.lo s.hi

theorem combineKind_lift (f : ℕ → ℕ) (hf : StrictMono f) (g h : Gap) :
    combineKind (g.lift f) (h.lift f) = combineKind g h := by
  have he := span_lift_eq_iff f hf g.span h.span
  have hgh := span_subset_lift_iff f hf g.span h.span
  have hhg := span_subset_lift_iff f hf h.span g.span
  by_cases eq : g.span = h.span
  · cases gk : g.kind <;> cases hk : h.kind <;>
      simp [combineKind, Gap.lift, eq, he.mpr eq, gk, hk]
  · have ne : g.span.lift f ≠ h.span.lift f := fun h' => eq (he.mp h')
    by_cases gh : g.span.subset h.span
    · simp [combineKind, Gap.lift, eq, ne, gh, hgh.mpr gh] <;> split <;> simp_all
    · have ng : ¬(g.span.lift f).subset (h.span.lift f) := fun h' => gh (hgh.mp h')
      by_cases hg : h.span.subset g.span
      · simp [combineKind, Gap.lift, eq, ne, gh, ng, hg, hhg.mpr hg] <;> split <;> simp_all
      · have nh : ¬(h.span.lift f).subset (g.span.lift f) := fun h' => hg (hhg.mp h')
        simp [combineKind, Gap.lift, eq, ne, gh, ng, hg, nh]

theorem mergeGap_lift (f : ℕ → ℕ) (hf : StrictMono f) (g h : Gap) :
    mergeGap (g.lift f) (h.lift f) = (mergeGap g h).map (Gap.lift f) := by
  have hn : ((g.lift f).span.inter (h.lift f).span).nonempty ↔
      (g.span.inter h.span).nonempty := by
    change ((g.span.lift f).inter (h.span.lift f)).nonempty ↔ _
    rw [← span_inter_lift f hf]
    exact span_nonempty_lift_iff f hf (g.span.inter h.span)
  by_cases hg : (g.span.inter h.span).nonempty
  · have hg' := hn.mpr hg
    rw [mergeGap, if_pos hg', mergeGap, if_pos hg]
    change [Gap.mk ((g.span.lift f).inter (h.span.lift f))
      (combineKind (g.lift f) (h.lift f))] =
      [Gap.mk ((g.span.inter h.span).lift f) (combineKind g h)]
    rw [combineKind_lift f hf, ← span_inter_lift f hf]
  · have hg' : ¬((g.lift f).span.inter (h.lift f).span).nonempty :=
      fun hh => hg (hn.mp hh)
    rw [mergeGap, if_neg hg', mergeGap, if_neg hg]
    rfl

theorem mergeOne_lift (f : ℕ → ℕ) (hf : StrictMono f) (g : Gap) (hs : List Gap) :
    mergeOne (g.lift f) (hs.map (Gap.lift f)) = (mergeOne g hs).map (Gap.lift f) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons, mergeOne, List.map_append, mergeGap_lift f hf, ih]

theorem mergeGaps_lift (f : ℕ → ℕ) (hf : StrictMono f) (gs hs : List Gap) :
    mergeGaps (gs.map (Gap.lift f)) (hs.map (Gap.lift f)) =
      (mergeGaps gs hs).map (Gap.lift f) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, mergeGaps, List.map_append, mergeOne_lift f hf, ih]

/-- Every labelled bottom-up gap, including its label, commutes with boundary expansion. -/
theorem bottomUp_lift (f : ℕ → ℕ) (hf : StrictMono f) (T : GapTree) :
    bottomUp (T.lift f) = (bottomUp T).map (Gap.lift f) := by
  induction T with
  | leaf gs => rfl
  | fork l r ihl ihr =>
    simp only [GapTree.lift, bottomUp, ihl, ihr, mergeGaps_lift f hf]

end BoundaryCompression
