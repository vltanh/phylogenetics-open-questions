import RTDMosaic.Witness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RTDMosaic

theorem moments_cons (g : ℕ) (gs : List ℕ) :
    moments (g :: gs) = addGap g (moments gs) := by
  simp [moments, addGap, Nat.add_comm]

theorem moments_append (xs ys : List ℕ) :
    moments (xs ++ ys) = addMoments (moments xs) (moments ys) := by
  simp [moments, addMoments, List.sum_append]

theorem returnGaps_cons_cons (k p q : ℕ) (ps : List ℕ) :
    returnGaps k (p :: q :: ps) = (q - (p + k)) :: returnGaps k (q :: ps) := by
  rfl

theorem greedy_accept (k ready p : ℕ) (ps : List ℕ) (hp : ready ≤ p) :
    greedyFrom k ready (p :: ps) = p :: greedyFrom k (p + k) ps := by
  simp [greedyFrom, hp]

theorem greedy_skip (k ready p : ℕ) (ps : List ℕ) (hp : p < ready) :
    greedyFrom k ready (p :: ps) = greedyFrom k ready ps := by
  simp [greedyFrom, Nat.not_le.mpr hp]

/-- Filtering occurrences before a suffix boundary is exactly a change of the
    starting threshold, even when the new suffix uses a different greedy phase. -/
theorem greedy_filter_lower (k lower ready : ℕ) (ps : List ℕ) :
    greedyFrom k ready (ps.filter fun p => lower ≤ p) =
      greedyFrom k (max lower ready) ps := by
  induction ps generalizing ready with
  | nil => rfl
  | cons p ps ih =>
      by_cases hl : lower ≤ p
      · by_cases hr : ready ≤ p
        · have hm : max lower ready ≤ p := max_le hl hr
          have hn : max lower (p + k) = p + k := max_eq_right (by omega)
          simp [List.filter_cons, hl, greedyFrom, hr, hm, ih, hn]
        · have hm : ¬max lower ready ≤ p := by omega
          simp [List.filter_cons, hl, greedyFrom, hr, hm, ih]
      · have hm : ¬max lower ready ≤ p := by omega
        simp [List.filter_cons, hl, greedyFrom, hm, ih]

/-- The suffix-DP recurrence uses the next greedily admissible occurrence,
    rather than the next occurrence in the full-string greedy match list. -/
theorem suffix_recurrence (k p q : ℕ) (ps tail : List ℕ)
    (hnext : greedyFrom k (p + k) ps = q :: tail) :
    suffixSummary k 0 (p :: ps) =
      addGap (q - (p + k)) (moments (returnGaps k (q :: tail))) := by
  simp [suffixSummary, greedyFrom, hnext, returnGaps, moments_cons]

theorem suffix_terminal (k p : ℕ) (ps : List ℕ)
    (hnext : greedyFrom k (p + k) ps = []) :
    suffixSummary k 0 (p :: ps) = ⟨0,0,0⟩ := by
  simp [suffixSummary, greedyFrom, hnext, returnGaps, moments]

theorem suffix_boundary_summary (k b : ℕ) (ps : List ℕ) :
    moments (returnGaps k (greedyFrom k 0 (ps.filter fun p => b ≤ p))) =
      suffixSummary k b ps := by
  simp [greedy_filter_lower, suffixSummary]

theorem equal_histograms_equal_moments (s t w : DNA)
    (h : returnHistogram s w = returnHistogram t w) :
    moments (literalReturns s w) = moments (literalReturns t w) := by
  have hp : (literalReturns s w).Perm (literalReturns t w) := by
    exact Quotient.exact h
  simp only [moments, Prod.mk.injEq]
  exact ⟨hp.length_eq, hp.sum_eq, (hp.map fun x => x*x).sum_eq⟩

theorem prefix_summary_extend (k p q : ℕ) (ps : List ℕ)
    (hq : lastPos (p::ps)+k ≤ q) :
    moments (returnGaps k ((p::ps) ++ [q])) =
      addGap (q-(lastPos (p::ps)+k)) (moments (returnGaps k (p::ps))) := by
  rw [returnGaps_bridge]
  simp [returnGaps, moments, addGap, List.sum_append, Nat.add_comm, Nat.add_left_comm]

/-- Every string is literal DNA; no run-formula premise occurs here. -/
theorem witness_lengths :
    parentP.length = 67 ∧ parentQ.length = 67 ∧ mosaic.length = 67 := by
  decide

theorem witness_single_crossover :
    mosaic = parentP.take 36 ++ parentQ.drop 36 := by
  decide

theorem witness_novel : mosaic ≠ parentP ∧ mosaic ≠ parentQ := by
  decide

/-- 1,364 nonempty DNA words, lengths 1 through 5. The empty-word component
    is defined as empty. The proof is a finite normalization of the literal
    matching function, not a histogram equality installed as a definition. -/
theorem witness_complete_profiles :
    observe 5 parentP = observe 5 mosaic ∧ observe 5 parentQ = observe 5 mosaic := by
  decide

theorem no_global_classifier (f : Observation 5 → Bool) :
    ¬(f (observe 5 parentP) = false ∧ f (observe 5 mosaic) = true) := by
  intro h
  rw [witness_complete_profiles.1] at h
  have hf : (false : Bool) = true := h.1.symm.trans h.2
  cases hf

theorem randomized_error_sum (p : Observation 5 → ℚ) :
    p (observe 5 parentP) + (1 - p (observe 5 mosaic)) = 1 := by
  rw [witness_complete_profiles.1]
  ring

/-- The classifier sees even the full parental profiles in this formulation. -/
theorem no_parent_aware_classifier
    (f : Observation 5 → Observation 5 → Observation 5 → Bool) :
    ¬(f (observe 5 parentP) (observe 5 parentQ) (observe 5 parentP) = false ∧
      f (observe 5 parentP) (observe 5 parentQ) (observe 5 mosaic) = true) := by
  exact no_global_classifier (f (observe 5 parentP) (observe 5 parentQ))

end RTDMosaic
