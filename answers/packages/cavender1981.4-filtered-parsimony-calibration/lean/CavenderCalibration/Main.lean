import CavenderCalibration.Tails

noncomputable section
open scoped BigOperators
namespace CavenderCalibration

theorem count_wrong_eq (xs : List Pattern) :
    count wrongPattern xs = count supportA xs + count supportB xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [count, wrongPattern, supportA, supportB] at * <;> omega

/-- Finite minimization over internal states, not an assumed score representation. -/
theorem parsimony_vote_identities (xs : List Pattern) :
    totalScore parsimonyTrue xs + count supportTrue xs =
      totalScore parsimonyA xs + count supportA xs ∧
    totalScore parsimonyTrue xs + count supportTrue xs =
      totalScore parsimonyB xs + count supportB xs := by
  induction xs with
  | nil => simp [totalScore, count]
  | cons x xs ih =>
    rcases x with ⟨a, b, c, d⟩
    rcases ih with ⟨ha, hb⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [totalScore, count, parsimonyTrue, parsimonyA, parsimonyB,
        extensionCost, change, supportTrue, supportA, supportB] <;> omega

theorem selected_error_iff_votes (xs : List Pattern) (k : ℕ) :
    selectedError xs k ↔
      (count supportTrue xs + k ≤ count supportA xs ∧
        count supportB xs + k ≤ count supportA xs) ∨
      (count supportTrue xs + k ≤ count supportB xs ∧
        count supportA xs + k ≤ count supportB xs) := by
  obtain ⟨ha, hb⟩ := parsimony_vote_identities xs
  unfold selectedError
  omega

theorem selected_error_le_wrong (xs : List Pattern) (k : ℕ)
    (h : selectedError xs k) : k ≤ count wrongPattern xs := by
  rw [selected_error_iff_votes] at h
  rw [count_wrong_eq]
  omega

/-- Exact conservative calibration for the actually selected best quartet. -/
theorem selected_error_bound {n : ℕ} (E : Experiment n) (k : ℕ) :
    errorProbability E k ≤ binTail n k := by
  calc
    errorProbability E k ≤ countTail E k := by
      apply run_mono
      intro xs
      by_cases h : selectedError xs k
      · simp [h, selected_error_le_wrong xs k h]
      · simp only [if_neg h]
        split_ifs <;> norm_num
    _ ≤ binTail n k := adaptive_binomial_domination E k

theorem allowed_counts (xs : List Pattern) (h : ∀ x ∈ xs, Allowed x) :
    count supportTrue xs = 0 ∧ count supportB xs = 0 ∧
      count wrongPattern xs = count supportA xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, Allowed y := by
      intro y hy
      exact h y (by simp [hy])
    obtain ⟨ht0, hb0, hw⟩ := ih ht
    rcases hx with ⟨hx0, hxb⟩
    simp [count, hx0, hxb, ht0, hb0, wrongPattern, hw]

theorem selected_error_iff_count_on_allowed (xs : List Pattern) (k : ℕ)
    (h : ∀ x ∈ xs, Allowed x) : selectedError xs k ↔ k ≤ count wrongPattern xs := by
  obtain ⟨ht, hb, hw⟩ := allowed_counts xs h
  rw [selected_error_iff_votes, ht, hb, hw]
  omega

theorem worst_run_congr (n : ℕ) {f g : List Pattern → ℝ}
    (h : ∀ xs, (∀ x ∈ xs, Allowed x) → f xs = g xs) :
    run (worstExperiment n) f = run (worstExperiment n) g := by
  induction n generalizing f g with
  | zero =>
    exact h [] (by simp)
  | succ n ih =>
    simp only [worstExperiment, run]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : Allowed x
    · congr 1
      apply ih
      intro xs hxs
      apply h
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · simpa [hy] using hx
      · exact hxs y hy
    · simp [worst_support x hx]

/-- One fixed stationary model attains the bound at every n and threshold k. -/
theorem selected_error_attainment (n k : ℕ) :
    errorProbability (worstExperiment n) k = binTail n k := by
  calc
    errorProbability (worstExperiment n) k = countTail (worstExperiment n) k := by
      apply worst_run_congr
      intro xs hxs
      simp [selected_error_iff_count_on_allowed xs k hxs]
    _ = binTail n k := worst_count_tail n k

/-- Worst-case rejection probability over all adaptive stationary quartet experiments. -/
theorem sharp_selected_error_size (n k : ℕ) :
    IsGreatest {z : ℝ | ∃ E : Experiment n, z = errorProbability E k} (binTail n k) := by
  constructor
  · exact ⟨worstExperiment n, (selected_error_attainment n k).symm⟩
  · intro z hz
    rcases hz with ⟨E, rfl⟩
    exact selected_error_bound E k

theorem count_replicate (p : Pattern → Bool) (x : Pattern) (n : ℕ) :
    count p (List.replicate n x) = if p x then n else 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    cases h : p x <;> simp [List.replicate_succ, count, ih, h, Nat.add_comm]

/-- Marginal assumptions alone do not justify a binomial tail calibration. -/
theorem repeated_error (n : ℕ) (hn : 0 < n) : repeatedError n n = 1 / 3 := by
  have hi (x : Pattern) : selectedError (List.replicate n x) n ↔ wrongPattern x = true := by
    rw [selected_error_iff_votes]
    simp only [count_replicate]
    rcases x with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [supportTrue, supportA, supportB, wrongPattern] <;> omega
  calc
    repeatedError n n = wrongRate worstSite := by
      unfold repeatedError wrongRate
      apply Finset.sum_congr rfl
      intro x _
      by_cases hw : wrongPattern x = true
      · simp [hw, (hi x).mpr hw]
      · have hselected : ¬ selectedError (List.replicate n x) n :=
          fun h => hw ((hi x).mp h)
        simp [hw, hselected]
    _ = 1 / 3 := worst_rate

end CavenderCalibration
