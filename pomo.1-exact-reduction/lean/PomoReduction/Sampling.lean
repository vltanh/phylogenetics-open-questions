import PomoReduction.Defs

namespace PomoReduction

lemma pair_ne {q : ℕ} (e : AllelePair q) : e.val.1 ≠ e.val.2 :=
  ne_of_lt e.property

theorem card_pairs (q : ℕ) : Fintype.card (AllelePair q) = q.choose 2 := by
  simpa [AllelePair, Fintype.card_subtype] using
    (Fintype.card_product_filter_lt (α := Fin q))

theorem card_states (q r : ℕ) :
    Fintype.card (State q r) = q + r * q.choose 2 := by
  simp [State, card_pairs]

lemma grid_pos (r : ℕ) (i : Fin r) : 0 < grid r i := by
  unfold grid
  positivity

lemma grid_lt_one (r : ℕ) (i : Fin r) : grid r i < 1 := by
  unfold grid
  have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
  rw [div_lt_one (by positivity)]
  linarith

lemma grid_injective (r : ℕ) : Function.Injective (grid r) := by
  intro i j h
  have hd : (r + 1 : ℝ) ≠ 0 := by positivity
  have h' : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 :=
    (div_left_inj' hd).mp h
  apply Fin.ext
  exact_mod_cast (add_right_cancel h')

lemma grid_strictMono (r : ℕ) : StrictMono (grid r) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hijv
  unfold grid
  exact div_lt_div_of_pos_right (add_lt_add_right hij' 1) (by positivity)

lemma frequency_edge_left {q r : ℕ} (i : Fin r) (e : AllelePair q) :
    frequency (.inr (i, e) : State q r) e.val.1 = grid r i := by
  simp [frequency]

lemma frequency_edge_right {q r : ℕ} (i : Fin r) (e : AllelePair q) :
    frequency (.inr (i, e) : State q r) e.val.2 = 1 - grid r i := by
  simp [frequency, (pair_ne e).symm]

lemma different_pair_missing_endpoint {q : ℕ} (e f : AllelePair q) (h : e ≠ f) :
    (f.val.1 ≠ e.val.1 ∧ f.val.1 ≠ e.val.2) ∨
    (f.val.2 ≠ e.val.1 ∧ f.val.2 ≠ e.val.2) := by
  by_contra hn
  push_neg at hn
  have he := e.property
  have hf := f.property
  have hends : f.val.1 = e.val.1 ∧ f.val.2 = e.val.2 := by
    rcases eq_or_ne f.val.1 e.val.1 with h1 | h1
    · have h2 : f.val.2 = e.val.2 := by
        by_contra h2
        have h21 : f.val.2 = e.val.1 := by tauto
        omega
      exact ⟨h1, h2⟩
    · have h12 : f.val.1 = e.val.2 := by tauto
      have h2 : f.val.2 = e.val.1 ∨ f.val.2 = e.val.2 := by tauto
      rcases h2 with h2 | h2 <;> omega
  apply h
  apply Subtype.ext
  exact Prod.ext hends.1.symm hends.2.symm

theorem canonical_word_length {q s : ℕ} (c : State q s) :
    (canonicalWord c).length = s + 1 := by
  rcases c with a | ⟨j, e⟩
  · simp [canonicalWord]
  · simp only [canonicalWord, List.length_append, List.length_replicate]
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega

/-- The table is made from actual one-allele-per-tip word probabilities,
not observation of the hidden population state. -/
theorem sampling_entry_is_probability {q r s : ℕ}
    (z : State q r) (c : State q s) :
    samplingMatrix q r s z c = wordProbability z (canonicalWord c) := by
  rcases z with a | ⟨i, e⟩ <;> rcases c with b | ⟨j, f⟩
  · simp [samplingMatrix, wordProbability, canonicalWord, frequency,
      Matrix.one_apply, eq_comm]
  · by_cases h : f.val.1 = a
    · have h' : f.val.2 ≠ a := by
        intro he
        exact pair_ne f (h.trans he.symm)
      simp [samplingMatrix, wordProbability, canonicalWord, frequency, h, h']
    · simp [samplingMatrix, wordProbability, canonicalWord, frequency, h]
  · simp [samplingMatrix, pureBlock, wordProbability, canonicalWord]
  · by_cases h : e = f
    · subst f
      simp [samplingMatrix, edgeKernel, wordProbability, canonicalWord,
        frequency, (pair_ne e).symm]
    · rcases different_pair_missing_endpoint e f h with hmiss | hmiss
      · simp [samplingMatrix, Matrix.blockDiagonal_apply, h, wordProbability,
          canonicalWord, frequency, hmiss.1, hmiss.2]
      · simp [samplingMatrix, Matrix.blockDiagonal_apply, h, wordProbability,
          canonicalWord, frequency, hmiss.1, hmiss.2]

end PomoReduction
