module

public import RTDMosaic.Main

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

/-- `prop:boundary` A prefix has exactly the full raw starts whose matches finish by the cut. -/
theorem literal_starts_take (s w : DNA) (hw : w ≠ []) (b : ℕ) :
    literalStarts (s.take b) w = (literalStarts s w).filter fun p => p+w.length ≤ b := by
  apply (literalStarts_pairwise _ _).eq_of_mem_iff
    (List.Pairwise.filter _ (literalStarts_pairwise _ _))
  intro p
  rw [mem_starts_iff_window _ _ _ hw,List.mem_filter,mem_starts_iff_window _ _ _ hw,
    decide_eq_true_iff,window,List.drop_take,List.take_take]
  have := List.length_pos_iff.mpr hw
  by_cases h : p+w.length ≤ b
  · rw [min_eq_left (by omega),and_iff_left h]
    rfl
  · simp only [h,and_false,iff_false]
    intro he
    have hl := congrArg List.length he
    rw [List.length_take] at hl
    omega

/-- `prop:boundary` After translation the suffix starts are exactly those at or beyond the cut. -/
theorem literal_starts_drop (s w : DNA) (hw : w ≠ []) (b : ℕ) :
    offset b (literalStarts (s.drop b) w) = (literalStarts s w).filter fun p => b ≤ p := by
  apply (offset_pairwise _ _ (literalStarts_pairwise _ _)).eq_of_mem_iff
    (List.Pairwise.filter _ (literalStarts_pairwise _ _))
  intro p
  rw [mem_offset,mem_starts_iff_window _ _ _ hw,List.mem_filter,mem_starts_iff_window _ _ _ hw,
    decide_eq_true_iff,window,List.drop_drop]
  by_cases h : b ≤ p
  · rw [Nat.add_sub_of_le h,and_iff_right h,and_iff_left h]
    rfl
  · simp [h]

theorem mem_original (k ready : ℕ) (ps : List ℕ) :
    ∀ p ∈ greedyFrom k ready ps, p ∈ ps := by
  induction ps generalizing ready with
  | nil => simp [greedyFrom]
  | cons p ps ih =>
    rw [greedyFrom]
    split
    · intro q hq
      rw [List.mem_cons] at hq ⊢
      exact hq.imp_right (ih _ _)
    · intro q hq
      exact List.mem_cons_of_mem _ (ih _ _ hq)

theorem greedy_filter_upper (k b ready : ℕ) (ps : List ℕ) (hs : ps.Pairwise (· < ·)) :
    greedyFrom k ready (ps.filter fun p => p+k ≤ b) =
      (greedyFrom k ready ps).filter fun p => p+k ≤ b := by
  induction ps generalizing ready with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
    by_cases h : p+k ≤ b
    · by_cases hr : ready ≤ p <;> simp [greedyFrom,h,hr,ih _ ht]
    · have hn : ∀ q ∈ p::ps, ¬decide (q+k ≤ b) = true := by
        intro q hq
        rw [decide_eq_true_iff]
        rcases List.mem_cons.mp hq with rfl|hq
        · exact h
        · have := hl q hq
          omega
      rw [List.filter_eq_nil_iff.mpr hn,List.filter_eq_nil_iff.mpr
        (fun q hq => hn q (mem_original _ _ _ q hq))]
      rfl

/-- `prop:boundary` Filtered starts give the literal prefix returns and the restarted suffix summary. -/
theorem fragment_boundaries (s w : DNA) (hw : w ≠ []) (b : ℕ) :
    literalReturns (s.take b) w = returnGaps w.length
      ((greedyFrom w.length 0 (literalStarts s w)).filter fun p => p+w.length ≤ b) ∧
    moments (literalReturns (s.drop b) w) = suffixSummary w.length b (literalStarts s w) := by
  constructor
  · rw [literalReturns,ite_eq_right hw,literal_starts_take s w hw b,greedy_filter_upper _ _ _ _
      (literalStarts_pairwise _ _)]
  · rw [←suffix_boundary_summary,←literal_starts_drop s w hw b,greedy_shift_zero,returnGaps_offset,
      literalReturns,ite_eq_right hw]

end RTDMosaic
