import WatermanCandidates.Defs

namespace WatermanCandidates

theorem gap_nonnegative {w : ℕ → ℝ} (hw : GapLaw w) (n : ℕ) : 0 ≤ w n := by
  have h := hw.monotone (Nat.zero_le n)
  simpa only [hw.zero] using h

theorem alignment_lower_bound {α : Type*} {a b : ℕ → α} {δ : α → α → ℝ}
    {w : ℕ → ℝ} (hw : GapLaw w) (hδ : ∀ x y, 0 ≤ δ x y)
    {i j : ℕ} {c : ℝ} (h : Alignment a b δ w i j c) : prefixCost w i j ≤ c := by
  induction h with
  | empty => simp [prefixCost, lengthDifference, hw.zero]
  | @pair i j c h ih =>
      have hd : lengthDifference (i + 1) (j + 1) = lengthDifference i j := by
        unfold lengthDifference
        omega
      simp only [prefixCost, hd] at *
      linarith [hδ (a i) (b j)]
  | @delete i j c k hk h ih =>
      have hd : lengthDifference (i + k) j ≤ lengthDifference i j + k := by
        unfold lengthDifference
        omega
      calc
        prefixCost w (i + k) j ≤ w (lengthDifference i j + k) := hw.monotone hd
        _ ≤ w (lengthDifference i j) + w k := hw.subadditive _ _
        _ ≤ c + w k := add_le_add_right ih _
  | @insert i j c k hk h ih =>
      have hd : lengthDifference i (j + k) ≤ lengthDifference i j + k := by
        unfold lengthDifference
        omega
      calc
        prefixCost w i (j + k) ≤ w (lengthDifference i j + k) := hw.monotone hd
        _ ≤ w (lengthDifference i j) + w k := hw.subadditive _ _
        _ ≤ c + w k := add_le_add_right ih _

theorem diagonal_alignment {α : Type*} (a : ℕ → α) (δ : α → α → ℝ)
    (w : ℕ → ℝ) (hδ : ∀ x, δ x x = 0) (n : ℕ) : Alignment a a δ w n n 0 := by
  induction n with
  | zero => exact Alignment.empty
  | succ n ih =>
      simpa [hδ] using (Alignment.pair ih)

theorem identical_feasible {α : Type*} (a : ℕ → α) (δ : α → α → ℝ)
    {w : ℕ → ℝ} (hw : GapLaw w) (hδ : ∀ x, δ x x = 0) (i j : ℕ) :
    Alignment a a δ w i j (prefixCost w i j) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hk : 0 < j - i := by omega
    have hn : i + (j - i) = j := by omega
    have hd : lengthDifference i j = j - i := by unfold lengthDifference; omega
    simpa [prefixCost, hd, hn] using
      (Alignment.insert (j - i) hk (diagonal_alignment a δ w hδ i))
  · subst j
    simpa [prefixCost, lengthDifference, hw.zero] using diagonal_alignment a δ w hδ i
  · have hk : 0 < i - j := by omega
    have hn : j + (i - j) = i := by omega
    have hd : lengthDifference i j = i - j := by unfold lengthDifference; omega
    simpa [prefixCost, hd, hn] using
      (Alignment.delete (i - j) hk (diagonal_alignment a δ w hδ j))

/-- Paper Theorem 1: the closed form is the actual minimum over all block-gap alignments. -/
theorem identical_optimum {α : Type*} (a : ℕ → α) (δ : α → α → ℝ)
    {w : ℕ → ℝ} (hw : GapLaw w) (hnonneg : ∀ x y, 0 ≤ δ x y)
    (hzero : ∀ x, δ x x = 0) (i j : ℕ) :
    IsOptimum a a δ w i j (prefixCost w i j) := by
  exact ⟨identical_feasible a δ hw hzero i j,
    fun _ h => alignment_lower_bound hw hnonneg h⟩

/-- Paper Theorem 2: the displayed horizontal value is an attained minimum. -/
theorem horizontal_minimum {w : ℕ → ℝ} (hw : GapLaw w) (i j : ℕ) (hj : 0 < j) :
    IsLeast (horizontalChoices w i j) (horizontalCost w i j) := by
  by_cases hji : j ≤ i + 1
  · have hd : lengthDifference i (j - 1) = i + 1 - j := by
      unfold lengthDifference
      omega
    have hg : j - (j - 1) = 1 := by omega
    constructor
    · refine ⟨j - 1, by omega, ?_⟩
      simp [horizontalCost, hji, prefixCost, hd, hg]
    · rintro c ⟨k, hk, rfl⟩
      have hleft : i + 1 - j ≤ lengthDifference i k := by
        unfold lengthDifference
        omega
      have hright : 1 ≤ j - k := by omega
      simpa only [horizontalCost, if_pos hji, prefixCost] using
        add_le_add (hw.monotone hleft) (hw.monotone hright)
  · have hij : i < j := by omega
    constructor
    · refine ⟨i, hij, ?_⟩
      simp [horizontalCost, hji, prefixCost, lengthDifference, hw.zero]
    · rintro c ⟨k, hk, rfl⟩
      simp only [horizontalCost, if_neg hji, prefixCost]
      by_cases hki : k ≤ i
      · have hlen : j - i ≤ j - k := by omega
        have hmono := hw.monotone hlen
        have hpos := gap_nonnegative hw (lengthDifference i k)
        linarith
      · have hd : lengthDifference i k = k - i := by unfold lengthDifference; omega
        have hsum : (k - i) + (j - k) = j - i := by omega
        simpa only [hd, hsum] using hw.subadditive (k - i) (j - k)

/-- Paper Theorem 3(a): exact candidate condition, including linear/degenerate gap laws. -/
theorem new_candidate_iff (w : ℕ → ℝ) (i l : ℕ) :
    NewCandidate w i l ↔ l ≤ i ∨ w (l + 1 - i) = w (l - i) + w 1 := by
  by_cases hli : l ≤ i
  · have hj : l + 1 ≤ i + 1 := by omega
    have hd : lengthDifference i l = i - l := by unfold lengthDifference; omega
    have he : i + 1 - (l + 1) = i - l := by omega
    simp [NewCandidate, horizontalCost, hj, prefixCost, hd, he, hli]
  · have hj : ¬l + 1 ≤ i + 1 := by omega
    have hd : lengthDifference i l = l - i := by unfold lengthDifference; omega
    simp [NewCandidate, horizontalCost, hj, prefixCost, hd, hli]

theorem new_candidate_iff_le {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (i l : ℕ) :
    NewCandidate w i l ↔ l ≤ i := by
  rw [new_candidate_iff]
  constructor
  · rintro (h | h)
    · exact h
    · by_contra hn
      have hk : 0 < l - i := by omega
      have he : l + 1 - i = (l - i) + 1 := by omega
      have hs := hstrict (l - i) hk
      rw [he] at h
      linarith
  · exact Or.inl

/-- Paper Theorem 3(b): every admissible index, up to the diagonal, is admitted. -/
theorem candidate_set_exact {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (i m : ℕ) :
    candidateSet w i m = Finset.range (min (i + 1) m) := by
  ext l
  simp only [candidateSet, Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [new_candidate_iff_le hstrict]
  omega

theorem candidate_count {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (i m : ℕ) :
    (candidateSet w i m).card = min (i + 1) m := by
  rw [candidate_set_exact hstrict]
  simp

/-- Paper Theorem 4(a): admission before/on the diagonal is unique, not a tie. -/
theorem strict_newborn {w : ℕ → ℝ} (hmono : StrictMono w) (i l k : ℕ)
    (hli : l ≤ i) (hkl : k < l) :
    prefixCost w i l + w 1 < prefixCost w i k + w (l + 1 - k) := by
  have hd : lengthDifference i l < lengthDifference i k := by
    unfold lengthDifference
    omega
  have hg : 1 ≤ l + 1 - k := by omega
  have hleft := hmono hd
  have hright := hmono.monotone hg
  unfold prefixCost
  linarith

/-- Paper Theorem 4(b): this counterexample is easy for permanent-dominance pruning. -/
theorem newer_dominates {w : ℕ → ℝ} (hmono : StrictMono w) (i l k j : ℕ)
    (hli : l ≤ i) (hkl : k < l) (hlj : l < j) :
    prefixCost w i l + w (j - l) < prefixCost w i k + w (j - k) := by
  have hd : lengthDifference i l < lengthDifference i k := by
    unfold lengthDifference
    omega
  have hg : j - l ≤ j - k := by omega
  have hleft := hmono hd
  have hright := hmono.monotone hg
  unfold prefixCost
  linarith

end WatermanCandidates
