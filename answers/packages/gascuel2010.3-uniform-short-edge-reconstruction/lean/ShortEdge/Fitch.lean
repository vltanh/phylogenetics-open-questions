import ShortEdge.Probability

namespace ShortEdge

open Finset

noncomputable section

variable {A : Type*} [DecidableEq A]

theorem fitch_comm (S T : Finset A) : fitch S T = fitch T S := by
  simp only [fitch, inter_comm T S, union_comm T S]

theorem fitch_singleton_left (s : A) {T : Finset A} (h : s ∈ T) :
    fitch {s} T = {s} := by
  simp [fitch, singleton_inter_of_mem h]

theorem mem_fitch_singleton_left (s : A) (T : Finset A) : s ∈ fitch {s} T := by
  by_cases h : s ∈ T
  · simp [fitch_singleton_left s h]
  · simp [fitch, singleton_inter_of_notMem h]

theorem mem_fitch_of_both {s : A} {S T : Finset A} (hS : s ∈ S) (hT : s ∈ T) :
    s ∈ fitch S T := by
  have h : S ∩ T ≠ ∅ := ne_empty_of_mem (mem_inter.mpr ⟨hS, hT⟩)
  simp [fitch, h, hS, hT]

theorem fitch_nonempty {S T : Finset A} (hS : S.Nonempty) (hT : T.Nonempty) :
    (fitch S T).Nonempty := by
  unfold fitch
  split_ifs with h
  · exact union_nonempty.mpr (Or.inl hS)
  · exact nonempty_iff_ne_empty.mpr h

theorem failure_indicator_bound (s : A) (S T : Finset A) :
    failureIndicator s (fitch S T) ≤
      mergeFailure (failureIndicator s S) (exclusionIndicator s S)
        (failureIndicator s T) (exclusionIndicator s T) := by
  by_cases hS : S = {s}
  · subst S
    by_cases hm : s ∈ T
    · simp [fitch_singleton_left s hm, failureIndicator, exclusionIndicator, indicator,
        mergeFailure, hm]
    · have hn : T ≠ {s} := by intro h; simp [h] at hm
      simpa [failureIndicator, exclusionIndicator, indicator, mergeFailure, hm, hn]
        using indicator_le_one (fitch {s} T ≠ {s})
  · by_cases hT : T = {s}
    · subst T
      by_cases hm : s ∈ S
      · rw [fitch_comm, fitch_singleton_left s hm]
        simp [failureIndicator, exclusionIndicator, indicator, mergeFailure, hm]
      · simpa [failureIndicator, exclusionIndicator, indicator, mergeFailure, hm, hS]
          using indicator_le_one (fitch S {s} ≠ {s})
    · simpa [failureIndicator, indicator, mergeFailure, hS, hT]
        using indicator_le_one (fitch S T ≠ {s})

theorem exclusion_indicator_bound (s : A) (S T : Finset A) :
    exclusionIndicator s (fitch S T) ≤
      mergeExclusion (failureIndicator s S) (exclusionIndicator s S)
        (failureIndicator s T) (exclusionIndicator s T) := by
  by_cases hS : S = {s}
  · subst S
    simp [failureIndicator, exclusionIndicator, indicator, mergeExclusion,
      mem_fitch_singleton_left]
  · by_cases hT : T = {s}
    · subst T
      have hm : s ∈ fitch S {s} := by
        rw [fitch_comm]
        exact mem_fitch_singleton_left s S
      simp [failureIndicator, exclusionIndicator, indicator, mergeExclusion, hm]
    · by_cases hmS : s ∈ S <;> by_cases hmT : s ∈ T
      · simp [failureIndicator, exclusionIndicator, indicator, mergeExclusion, hS, hT,
          hmS, hmT, mem_fitch_of_both hmS hmT]
      all_goals
        simpa [failureIndicator, exclusionIndicator, indicator, mergeExclusion,
          hS, hT, hmS, hmT] using indicator_le_one (s ∉ fitch S T)

variable [Fintype A]

theorem merge_failure_bound (P Q : Law (Finset A)) (s : A) :
    failure (mergeLaw P Q) s ≤
      mergeFailure (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
  rw [failure, mergeLaw, expectation_bind]
  simp_rw [expectation_bind, expectation_pure]
  calc
    expectation P (fun S => expectation Q (fun T => failureIndicator s (fitch S T))) ≤
        expectation P (fun S => expectation Q (fun T =>
          mergeFailure (failureIndicator s S) (exclusionIndicator s S)
            (failureIndicator s T) (exclusionIndicator s T))) := by
      apply expectation_mono
      intro S
      exact expectation_mono Q fun T => failure_indicator_bound s S T
    _ = mergeFailure (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
      simp only [mergeFailure, expectation_add, expectation_sub,
        expectation_const_mul, expectation_mul_const, expectation_const,
        failure, exclusion]

theorem merge_exclusion_bound (P Q : Law (Finset A)) (s : A) :
    exclusion (mergeLaw P Q) s ≤
      mergeExclusion (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
  rw [exclusion, mergeLaw, expectation_bind]
  simp_rw [expectation_bind, expectation_pure]
  calc
    expectation P (fun S => expectation Q (fun T => exclusionIndicator s (fitch S T))) ≤
        expectation P (fun S => expectation Q (fun T =>
          mergeExclusion (failureIndicator s S) (exclusionIndicator s S)
            (failureIndicator s T) (exclusionIndicator s T))) := by
      apply expectation_mono
      intro S
      exact expectation_mono Q fun T => exclusion_indicator_bound s S T
    _ = mergeExclusion (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
      simp only [mergeExclusion, expectation_add, expectation_sub,
        expectation_const_mul, expectation_mul_const, expectation_const,
        failure, exclusion]

theorem merge_envelope {d₁ c₁ d₂ c₂ d c : ℝ}
    (h₁ : 0 ≤ c₁ ∧ c₁ ≤ d₁ ∧ d₁ ≤ 1)
    (h₂ : 0 ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 1)
    (hd₁ : d₁ ≤ d) (hc₁ : c₁ ≤ c) (hd₂ : d₂ ≤ d) (hc₂ : c₂ ≤ c)
    (h : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    mergeFailure d₁ c₁ d₂ c₂ ≤ mergeFailure d c d c ∧
    mergeExclusion d₁ c₁ d₂ c₂ ≤ mergeExclusion d c d c := by
  have hF₁ := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr h₂.2.2)
  have hF₂ := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr h₂.2.1)
  have hF₃ := mul_nonneg (sub_nonneg.mpr hc₂) (sub_nonneg.mpr h.2.2)
  have hF₄ := mul_nonneg (sub_nonneg.mpr hd₂) (sub_nonneg.mpr h.2.1)
  have hC₁ := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr h₂.2.1)
  have hC₂ := mul_nonneg (sub_nonneg.mpr hd₁) h₂.1
  have hC₃ := mul_nonneg (sub_nonneg.mpr hc₂) (sub_nonneg.mpr h.2.1)
  have hC₄ := mul_nonneg (sub_nonneg.mpr hd₂) h.1
  dsimp [mergeFailure, mergeExclusion]
  constructor <;> nlinarith

end

end ShortEdge
