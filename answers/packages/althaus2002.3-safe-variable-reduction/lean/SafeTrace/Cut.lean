module

public import SafeTrace.Defs

@[expose] public section

open scoped BigOperators

namespace SafeTrace

private def gapValue (g : ℕ → ℕ → ℝ) (start finish : ℕ) : ℝ :=
  if start < finish then g (start + 1) finish else 0

private theorem premium_nonneg (g : ℕ → ℕ → ℝ) (length cut : ℕ) :
    0 ≤ premium g length cut := by
  classical
  unfold premium
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem split_run (g : ℕ → ℕ → ℝ) (start cut finish length : ℕ)
    (hstart : start ≤ cut) (hfinish : cut ≤ finish) (hlength : finish ≤ length) :
    gapValue g start finish ≤ gapValue g start cut + gapValue g cut finish +
      premium g length cut := by
  rcases hstart.eq_or_lt with h | h
  · subst start
    simpa [gapValue] using add_le_add_left (premium_nonneg g length cut)
      (gapValue g cut finish)
  rcases hfinish.eq_or_lt with he | he
  · subst finish
    simpa [gapValue] using add_le_add_left (premium_nonneg g length cut)
      (gapValue g start cut)
  have hTerm : g (start + 1) finish - g (start + 1) cut - g (cut + 1) finish ≤
      premium g length cut := by
    classical
    unfold premium
    apply Finset.le_max'
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(start + 1, finish), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, by dsimp; omega⟩
  simp only [gapValue, ite_eq_left h, ite_eq_left he, ite_eq_left (h.trans he)]
  linarith

private theorem gap_weight (cost : Label → ℝ) (start finish : Index) :
    weight cost (gapLabels start finish) =
      gapValue (leftCost cost) start.1 finish.1 + gapValue (rightCost cost) start.2 finish.2 := by
  simp only [gapLabels, weight, List.map_append, List.sum_append]
  congr 1
  · by_cases h : start.1 < finish.1 <;> simp [h, gapValue, leftCost]
  · by_cases h : start.2 < finish.2 <;> simp [h, gapValue, rightCost]

private theorem split_gap (cost : Label → ℝ) (start cut finish length : Index)
    (hStart : start.1 ≤ cut.1 ∧ start.2 ≤ cut.2)
    (hFinish : cut.1 ≤ finish.1 ∧ cut.2 ≤ finish.2)
    (hLength : finish.1 ≤ length.1 ∧ finish.2 ≤ length.2) :
    weight cost (gapLabels start finish) ≤
      weight cost (gapLabels start cut) + weight cost (gapLabels cut finish) +
        premium (leftCost cost) length.1 cut.1 + premium (rightCost cost) length.2 cut.2 := by
  simp only [gap_weight]
  have hLeft := split_run (leftCost cost) start.1 cut.1 finish.1 length.1
    hStart.1 hFinish.1 hLength.1
  have hRight := split_run (rightCost cost) start.2 cut.2 finish.2 length.2
    hStart.2 hFinish.2 hLength.2
  linarith

private theorem trace_cons (cost : Label → ℝ) (start finish p : Index) (tail : Matches) :
    traceScore cost start finish (p :: tail) =
      weight cost (gapLabels start (p.1 - 1, p.2 - 1)) +
        cost (.aligned p.1 p.2) + traceScore cost p finish tail := by
  rcases p with ⟨i, j⟩
  simp [traceScore, traceLabels, weight, add_assoc]

private theorem split_trace (cost : Label → ℝ) (start finish cut : Index) (pairs : Matches)
    (hm : inRectangle start finish pairs)
    (hs : start.1 ≤ cut.1 ∧ start.2 ≤ cut.2)
    (hc : cut.1 ≤ finish.1 ∧ cut.2 ≤ finish.2)
    (hAligned : ∀ p ∈ pairs,
      (p.1 ≤ cut.1 ∧ p.2 ≤ cut.2) ∨ (cut.1 < p.1 ∧ cut.2 < p.2)) :
    traceScore cost start finish pairs ≤
      traceScore cost start cut (leftFragment cut pairs) +
      traceScore cost cut finish (rightFragment cut pairs) +
      premium (leftCost cost) finish.1 cut.1 + premium (rightCost cost) finish.2 cut.2 := by
  induction pairs generalizing start with
  | nil =>
    simpa [leftFragment, rightFragment, traceScore, traceLabels] using
      split_gap cost start cut finish finish hs hc ⟨le_rfl, le_rfl⟩
  | cons p tail ih =>
    obtain ⟨hRect, hOrdered⟩ := hm
    have hp := hRect p List.mem_cons_self
    obtain ⟨hNext, hTail⟩ := List.pairwise_cons.mp hOrdered
    rcases hAligned p List.mem_cons_self with hLeft | hRight
    · have hExclude : ¬ (cut.1 < p.1 ∧ cut.2 < p.2) := fun h =>
        (not_lt_of_ge hLeft.1) h.1
      have hRectTail : inRectangle p finish tail :=
        ⟨fun q hq => ⟨(hNext q hq).1, (hNext q hq).2,
          (hRect q (List.mem_cons_of_mem _ hq)).2.2⟩, hTail⟩
      have hRec := ih p hRectTail hLeft (fun q hq => hAligned q (List.mem_cons_of_mem _ hq))
      have hLf : leftFragment cut (p :: tail) = p :: leftFragment cut tail := by
        simp [leftFragment, hLeft]
      have hRf : rightFragment cut (p :: tail) = rightFragment cut tail := by
        simp [rightFragment, hExclude]
      rw [hLf, hRf, trace_cons, trace_cons]
      linarith
    · have hAll : ∀ q ∈ p :: tail, cut.1 < q.1 ∧ cut.2 < q.2 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hRight
        · exact ⟨hRight.1.trans (hNext q hq).1, hRight.2.trans (hNext q hq).2⟩
      have hNone : leftFragment cut (p :: tail) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        simp only [Bool.not_eq_true, decide_eq_false_iff_not]
        exact fun h => (not_le_of_gt (hAll q hq).1) h.1
      have hKeep : rightFragment cut (p :: tail) = p :: tail := by
        apply List.filter_eq_self.mpr
        intro q hq
        exact decide_eq_true (hAll q hq)
      have hBefore : cut.1 ≤ (p.1 - 1, p.2 - 1).1 ∧ cut.2 ≤ (p.1 - 1, p.2 - 1).2 :=
        ⟨by omega, by omega⟩
      have hAfter : (p.1 - 1, p.2 - 1).1 ≤ finish.1 ∧
          (p.1 - 1, p.2 - 1).2 ≤ finish.2 :=
        ⟨by omega, by omega⟩
      have hGap := split_gap cost start cut (p.1 - 1, p.2 - 1) finish hs hBefore hAfter
      rw [hNone, hKeep, trace_cons, trace_cons]
      change _ ≤ weight cost (gapLabels start cut) + _ + _ + _
      linarith

/-- Equations (1) and (2), both orientations of gaps can cross a cut. -/
theorem cutPremium (cost : Label → ℝ) (finish cut : Index) (pairs : Matches)
    (hm : inRectangle (0, 0) finish pairs)
    (hc : cut.1 ≤ finish.1 ∧ cut.2 ≤ finish.2)
    (hAligned : ∀ p ∈ pairs,
      (p.1 ≤ cut.1 ∧ p.2 ≤ cut.2) ∨ (cut.1 < p.1 ∧ cut.2 < p.2)) :
    traceScore cost (0, 0) finish pairs ≤
      traceScore cost (0, 0) cut (leftFragment cut pairs) +
      traceScore cost cut finish (rightFragment cut pairs) +
      premium (leftCost cost) finish.1 cut.1 + premium (rightCost cost) finish.2 cut.2 :=
  split_trace cost (0, 0) finish cut pairs hm ⟨Nat.zero_le _, Nat.zero_le _⟩ hc hAligned

/-- Equation (2), the pair projection is bounded by both the optimum and the split cap. -/
theorem projectedCutCap (cost : Label → ℝ) (finish cut : Index) (pairs : Matches)
    (hm : inRectangle (0, 0) finish pairs)
    (hc : cut.1 ≤ finish.1 ∧ cut.2 ≤ finish.2)
    (hAligned : ∀ p ∈ pairs,
      (p.1 ≤ cut.1 ∧ p.2 ≤ cut.2) ∨ (cut.1 < p.1 ∧ cut.2 < p.2))
    (opt first last : ℝ)
    (hOpt : traceScore cost (0, 0) finish pairs ≤ opt)
    (hFirst : traceScore cost (0, 0) cut (leftFragment cut pairs) ≤ first)
    (hLast : traceScore cost cut finish (rightFragment cut pairs) ≤ last) :
    traceScore cost (0, 0) finish pairs ≤ cutCap opt first last
      (premium (leftCost cost) finish.1 cut.1) (premium (rightCost cost) finish.2 cut.2) := by
  unfold cutCap
  refine le_min hOpt ?_
  have hSplit := cutPremium cost finish cut pairs hm hc hAligned
  linarith

/-- Theorem 2, optimizing over the same cut on both incident pair projections. -/
theorem sharedCut {H : Type*} [Fintype H] (sizes : H → ℕ)
    (used : (h : H) → Fin (sizes h + 1)) (contribution : H → ℝ)
    (iCap jCap : (h : H) → Fin (sizes h + 1) → ℝ) (upper : H → ℝ)
    (hpair : ∀ h, contribution h ≤ iCap h (used h) + jCap h (used h))
    (hmax : ∀ h (p : Fin (sizes h + 1)), iCap h p + jCap h p ≤ upper h) :
    (∑ h, contribution h) ≤ ∑ h, upper h :=
  Finset.sum_le_sum fun h _ => (hpair h).trans (hmax h (used h))

end SafeTrace
