import PomoReduction.Rank

namespace PomoReduction

open Finset Matrix

theorem frequency_nonnegative {q r : ℕ} (z : State q r) (a : Fin q) :
    0 ≤ frequency z a := by
  rcases z with b | ⟨i, e⟩
  · simp only [frequency]
    split_ifs <;> norm_num
  · simp only [frequency]
    split_ifs
    · exact (grid_pos r i).le
    · exact sub_nonneg.mpr (grid_lt_one r i).le
    · norm_num

theorem frequency_sum {q r : ℕ} (z : State q r) :
    ∑ a : Fin q, frequency z a = 1 := by
  rcases z with b | ⟨i, e⟩
  · simp [frequency]
  · have hfun : frequency (.inr (i, e) : State q r) =
        fun a => (if a = e.val.1 then grid r i else 0) +
          (if a = e.val.2 then 1 - grid r i else 0) := by
      funext a
      by_cases h1 : a = e.val.1
      · simp [frequency, h1, pair_ne e]
      · simp [frequency, h1]
    rw [hfun, Finset.sum_add_distrib]
    simp <;> ring

theorem frequency_injective (q r : ℕ) :
    Function.Injective (frequency (q := q) (r := r)) := by
  intro z z' hz
  by_contra hne
  apply square_sampling_nonsingular q r
  apply Matrix.det_zero_of_row_eq hne
  funext c
  rw [sampling_entry_is_probability, sampling_entry_is_probability]
  simp only [wordProbability]
  rw [hz]

lemma ofFn_probability {q r s : ℕ} (z : State q r) (w : Fin (s + 1) → Fin q) :
    wordProbability z (List.ofFn w) = fullSamplingMatrix q r s z w := by
  simp [wordProbability, fullSamplingMatrix, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_succ]

lemma two_allele_word {q r s : ℕ} (w : Fin (s + 1) → Fin q)
    (e : AllelePair q) (hcover : ∀ t, w t = e.val.1 ∨ w t = e.val.2)
    (hleft : ∃ t, w t = e.val.1) (hright : ∃ t, w t = e.val.2) :
    ∃ j : Fin s, ∀ z : State q r,
      fullSamplingMatrix q r s z w = samplingMatrix q r s z (.inr (j, e)) := by
  classical
  let L : Finset (Fin (s + 1)) := Finset.univ.filter (fun t => w t = e.val.1)
  have hpos : 0 < L.card := by
    obtain ⟨t, ht⟩ := hleft
    exact Finset.card_pos.mpr ⟨t, by simp [L, ht]⟩
  have hlt : L.card < s + 1 := by
    have hsub : L ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      obtain ⟨t, ht⟩ := hright
      have hmem : t ∈ L := by rw [heq]; simp
      have hfirst : w t = e.val.1 := by simpa [L] using hmem
      exact pair_ne e (hfirst.symm.trans ht)
    simpa using Finset.card_lt_card hsub
  let j : Fin s := ⟨L.card - 1, by omega⟩
  refine ⟨j, ?_⟩
  intro z
  have hfirst : j.val + 1 = L.card := by dsimp [j]; omega
  have hsecond : j.rev.val + 1 = Lᶜ.card := by
    rw [Finset.card_compl]
    simp only [Fintype.card_fin, Fin.val_rev]
    dsimp [j]
    omega
  have hfun : (fun t => frequency z (w t)) =
      (fun t => if t ∈ L then frequency z e.val.1 else frequency z e.val.2) := by
    funext t
    by_cases ht : t ∈ L
    · have hw : w t = e.val.1 := by simpa [L] using ht
      simp [ht, hw]
    · have hw : w t = e.val.2 := (hcover t).resolve_left (by simpa [L] using ht)
      simp [ht, hw]
  rw [fullSamplingMatrix, hfun, Finset.prod_ite]
  have hfilter : Finset.univ.filter (fun t => t ∈ L) = L := by ext t; simp
  have hcompl : Finset.univ.filter (fun t => t ∉ L) = Lᶜ := by ext t; simp
  rw [hfilter, hcompl, Finset.prod_const, Finset.prod_const,
    sampling_entry_is_probability]
  simp only [wordProbability, canonicalWord, List.map_append, List.map_replicate,
    List.prod_append, List.prod_replicate, hfirst, hsecond]

lemma three_allele_word_zero {q r s : ℕ} (w : Fin (s + 1) → Fin q)
    (a b c : Fin q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∃ t, w t = a) (hb : ∃ t, w t = b) (hc : ∃ t, w t = c) :
    ∀ z : State q r, fullSamplingMatrix q r s z w = 0 := by
  intro z
  have hzero : ∃ t, frequency z (w t) = 0 := by
    rcases z with d | ⟨i, e⟩
    · by_cases had : a = d
      · obtain ⟨t, ht⟩ := hb
        refine ⟨t, ?_⟩
        have hbd : b ≠ d := by intro h; exact hab (had.trans h.symm)
        simp [frequency, ht, hbd]
      · obtain ⟨t, ht⟩ := ha
        exact ⟨t, by simp [frequency, ht, had]⟩
    · have hmiss : (a ≠ e.val.1 ∧ a ≠ e.val.2) ∨
          (b ≠ e.val.1 ∧ b ≠ e.val.2) ∨
          (c ≠ e.val.1 ∧ c ≠ e.val.2) := by
        by_contra h
        push_neg at h
        rcases eq_or_ne a e.val.1 with h1 | h1 <;>
          rcases eq_or_ne b e.val.1 with h2 | h2 <;>
          rcases eq_or_ne c e.val.1 with h3 | h3 <;> aesop
      rcases hmiss with h | h | h
      · obtain ⟨t, ht⟩ := ha
        exact ⟨t, by simp [frequency, ht, h.1, h.2]⟩
      · obtain ⟨t, ht⟩ := hb
        exact ⟨t, by simp [frequency, ht, h.1, h.2]⟩
      · obtain ⟨t, ht⟩ := hc
        exact ⟨t, by simp [frequency, ht, h.1, h.2]⟩
  obtain ⟨t, ht⟩ := hzero
  exact Finset.prod_eq_zero (Finset.mem_univ t) ht

/-- Every full-word column is zero or literally a canonical column. -/
theorem full_word_column (q r s : ℕ) (w : Fin (s + 1) → Fin q) :
    (∀ z, fullSamplingMatrix q r s z w = 0) ∨
      ∃ c : State q s, ∀ z,
        fullSamplingMatrix q r s z w = samplingMatrix q r s z c := by
  classical
  let a := w 0
  by_cases ha : ∀ t, w t = a
  · right
    refine ⟨.inl a, ?_⟩
    intro z
    rw [sampling_entry_is_probability]
    simp [fullSamplingMatrix, ha, wordProbability, canonicalWord]
  · push_neg at ha
    obtain ⟨ib, hb⟩ := ha
    let b := w ib
    have hab : a ≠ b := Ne.symm hb
    by_cases htwo : ∀ t, w t = a ∨ w t = b
    · right
      rcases lt_or_gt_of_ne hab with h | h
      · let e : AllelePair q := ⟨(a, b), h⟩
        obtain ⟨j, hj⟩ := two_allele_word (r := r) w e htwo
          ⟨0, rfl⟩ ⟨ib, rfl⟩
        exact ⟨.inr (j, e), hj⟩
      · let e : AllelePair q := ⟨(b, a), h⟩
        obtain ⟨j, hj⟩ := two_allele_word (r := r) w e
          (fun t => (htwo t).symm) ⟨ib, rfl⟩ ⟨0, rfl⟩
        exact ⟨.inr (j, e), hj⟩
    · push_neg at htwo
      obtain ⟨ic, hc1, hc2⟩ := htwo
      exact Or.inl (three_allele_word_zero w a b (w ic) hab
        (Ne.symm hc1) (Ne.symm hc2) ⟨0, rfl⟩ ⟨ib, rfl⟩ ⟨ic, rfl⟩)

lemma canonical_column_in_full {q r s : ℕ} (c : State q s) :
    ∃ w : Fin (s + 1) → Fin q, ∀ z,
      samplingMatrix q r s z c = fullSamplingMatrix q r s z w := by
  let w : Fin (s + 1) → Fin q := fun t =>
    (canonicalWord c).get ⟨t.val, by rw [canonical_word_length]; exact t.isLt⟩
  have hw : List.ofFn w = canonicalWord c := by
    apply List.ext_getElem
    · simp [canonical_word_length]
    · intro i hi hi'
      simp only [List.getElem_ofFn, w]
      rfl
  refine ⟨w, ?_⟩
  intro z
  rw [sampling_entry_is_probability, ← hw, ofFn_probability]

theorem full_sampling_rank (q r s : ℕ) :
    (fullSamplingMatrix q r s).rank = q + min r s * q.choose 2 := by
  have hspan : Submodule.span ℝ (Set.range (fullSamplingMatrix q r s).col) =
      Submodule.span ℝ (Set.range (samplingMatrix q r s).col) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨w, rfl⟩
      rcases full_word_column q r s w with hz | ⟨c, hc⟩
      · have he : (fullSamplingMatrix q r s).col w = 0 := funext hz
        rw [he]
        exact Submodule.zero_mem _
      · have he : (fullSamplingMatrix q r s).col w =
            (samplingMatrix q r s).col c := funext hc
        rw [he]
        exact Submodule.subset_span ⟨c, rfl⟩
    · apply Submodule.span_le.mpr
      rintro v ⟨c, rfl⟩
      obtain ⟨w, hw⟩ := canonical_column_in_full (r := r) c
      have he : (samplingMatrix q r s).col c =
          (fullSamplingMatrix q r s).col w := funext hw
      rw [he]
      exact Submodule.subset_span ⟨w, rfl⟩
  rw [← Matrix.finrank_span_range_col, hspan, Matrix.finrank_span_range_col,
    sampling_rank]

theorem full_sampling_rank_iff (q r s : ℕ) (hq : 2 ≤ q) :
    (fullSamplingMatrix q r s).rank = Fintype.card (State q r) ↔ r ≤ s := by
  rw [full_sampling_rank, ← sampling_rank q r s]
  exact full_rank_iff q r s hq

end PomoReduction
