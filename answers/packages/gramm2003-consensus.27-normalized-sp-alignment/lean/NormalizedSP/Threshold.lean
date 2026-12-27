import NormalizedSP.EndToEnd

namespace NormalizedSP

/-- Every subthreshold of the same capped search has exact alignment semantics. -/
theorem banded_alignment_threshold {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      ∃ cs : List (Fin q → Option A), IsColumnAlignment words cs ∧
        AllowedPrefixes (inBand B) (fun _ => 0) cs ∧ columnsWeight weights cs ≤ k := by
  rw [bellman_correct _ _ _ k (by omega)]
  constructor
  · rintro ⟨c, n, hp, hc, _⟩
    obtain ⟨cs, hs, hn, ha, hcost, _⟩ := path_to_columns weights words (inBand B) hp
      (by simp [inBand])
    refine ⟨cs, ⟨hn, ?_⟩, ha, ?_⟩
    · intro i
      simpa using (hs i).2.symm
    · simpa only [hcost] using hc
  · rintro ⟨cs, ⟨hn, hw⟩, ha, hc⟩
    have hs : SourceSuffix words (fun _ => 0) cs := by
      intro i
      exact ⟨Nat.zero_le _, by simpa using (hw i).symm⟩
    have hp := columns_to_path weights words (inBand B) cs (fun _ => 0) hs hn ha
    have hf := lattice_path_fuel weights words (inBand B) hp
    exact ⟨columnsWeight weights cs, cs.length, hp, hc, by simpa using hf⟩

/-- Fix the searched band and cap at budget K. Every k≤K is still characterized
    by ordinary arbitrary alignments of all original input copies. -/
theorem normalized_original_threshold {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights)
    (K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      OriginalFeasible weights words k := by
  rw [banded_alignment_threshold weights words _ K k hk]
  constructor
  · rintro ⟨cs, ha, _, hc⟩
    exact columns_original_feasible weights words k cs ha hc
  · rintro ⟨n, rows, hwords, hcost⟩
    obtain ⟨reps, hr, hrcost⟩ := copy_representatives weights words hw rows hwords
    let cs := removeGapColumns (rowsToColumns reps)
    have hc : columnsWeight weights cs ≤ k := by
      rw [show cs = removeGapColumns (rowsToColumns reps) from rfl, clean_rows_cost]
      exact hrcost.trans hcost
    refine ⟨cs, ?_, weighted_alignment_band weights hw K hm cs (hc.trans hk), hc⟩
    have ha := clean_rows_is_alignment reps
    simpa only [cs, hr] using ha

/-- On acceptance, the computed value is feasible and is no greater than any
    feasible budget for the original unrestricted alignment problem. -/
theorem normalized_original_optimal_value {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    let v := bellman
      (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
      (K + 1) (∑ i, (words i).length) (fun _ => 0)
    v ≤ K → OriginalFeasible weights words v ∧
      ∀ k, OriginalFeasible weights words k → v ≤ k := by
  intro v hv
  refine ⟨(normalized_original_threshold weights words hw hm K v hv).mp le_rfl, ?_⟩
  intro k hk
  by_cases hsmall : k ≤ K
  · exact (normalized_original_threshold weights words hw hm K k hsmall).mpr hk
  · omega

end NormalizedSP
