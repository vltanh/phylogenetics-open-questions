module
public import F81Alignment.GTRProjection

@[expose] public section
noncomputable section
open scoped BigOperators NNReal
namespace GTRAlignment

def pairedScore (π : Frequencies) : ℝ :=
  harmonic (π.prob 0) (π.prob 2) * harmonic (π.prob 1) (π.prob 3)

theorem pairedScore_le (π : Frequencies) : pairedScore π ≤ 1 / 64 := by
  exact two_pairs_bound (π.positive 0) (π.positive 2) (π.positive 1) (π.positive 3)
    (by linarith [π.sum_four])

theorem pairedScore_small (π : Frequencies) (h : ∃ a, π.prob a ≤ 1 / 16) :
    pairedScore π ≤ 15 / 1024 := by
  obtain ⟨a, ha⟩ := h
  have hs := π.sum_four
  fin_cases a
  · exact two_pairs_small_bound (π.positive 0) (π.positive 2) (π.positive 1)
      (π.positive 3) (by linarith) ha
  · have hb := two_pairs_small_bound (π.positive 1) (π.positive 3) (π.positive 0)
      (π.positive 2) (by linarith) ha
    simpa only [pairedScore, mul_comm] using hb
  · have hb := two_pairs_small_bound (π.positive 2) (π.positive 0) (π.positive 1)
      (π.positive 3) (by linarith) ha
    rw [harmonic_comm (π.prob 2) (π.prob 0)] at hb
    exact hb
  · have hb := two_pairs_small_bound (π.positive 3) (π.positive 1) (π.positive 0)
      (π.positive 2) (by linarith) ha
    rw [harmonic_comm (π.prob 3) (π.prob 1)] at hb
    simpa only [pairedScore, mul_comm] using hb

theorem projectedScore_canonical (π : Frequencies) (A : Alignment)
    (h : projection A = [.both 0 2, .both 1 3]) :
    projectedScore π A = pairedScore π := by
  rw [projectedScore_eq, h]
  norm_num [PairStep.score, PairStep.weight, pairedScore]

theorem row_two {c d : Column} {i : Fin 4} {a b : State}
    (h : row [c, d] i = [a, b]) : c i = some a ∧ d i = some b := by
  cases hc : c i <;> cases hd : d i <;> simp_all [row]

/-- With only two columns, all four rows must emit in both. -/
theorem two_column_bound (K : ReversibleSemigroup) (l : QuartetLengths)
    (h : ∀ a, 1 / 16 ≤ K.freq.prob a) (c d : Column) (hf : Fits [c, d]) :
    likelihood K l [c, d] ≤ 15 / 1024 := by
  have hc₀ := row_two (show row [c, d] 0 = [0, 1] by simpa [input, canonicalIndex] using hf 0)
  have hc₁ := row_two (show row [c, d] 1 = [0, 1] by simpa [input, canonicalIndex] using hf 1)
  have hc₂ := row_two (show row [c, d] 2 = [2, 3] by simpa [input, canonicalIndex] using hf 2)
  have hc₃ := row_two (show row [c, d] 3 = [2, 3] by simpa [input, canonicalIndex] using hf 3)
  have hb₀ := full_site_bound K l h c 0 2 hc₁.1 hc₃.1 (by decide)
  have hb₁ := full_site_bound K l h d 1 3 hc₁.2 hc₃.2 (by decide)
  norm_num [hc₀.1, hc₂.1, pairWeight] at hb₀
  norm_num [hc₀.2, hc₂.2, pairWeight] at hb₁
  calc
    likelihood K l [c, d] = site K l c * site K l d := by simp [likelihood]
    _ ≤ ((13 / 14) * harmonic (K.freq.prob 0) (K.freq.prob 2)) *
        ((13 / 14) * harmonic (K.freq.prob 1) (K.freq.prob 3)) :=
      mul_le_mul hb₀ hb₁ (site_nonneg K l d)
        (mul_nonneg (by norm_num) (harmonic_nonneg (K.freq.nonneg 0) (K.freq.nonneg 2)))
    _ = (13 / 14 : ℝ) ^ 2 * pairedScore K.freq := by unfold pairedScore; ring
    _ ≤ (13 / 14 : ℝ) ^ 2 * (1 / 64) :=
      mul_le_mul_of_nonneg_left (pairedScore_le K.freq) (sq_nonneg _)
    _ ≤ 15 / 1024 := by norm_num

theorem observed_site_bound (K : ReversibleSemigroup) (l : QuartetLengths)
    (h : ∀ a, 1 / 16 ≤ K.freq.prob a) (c : Column) (hc : FullColumn c) :
    site K l c ≤ 13 / 16 := by
  obtain ⟨i, hi⟩ := hc
  cases hci : c i with
  | none => exact False.elim (hi hci)
  | some a => exact (site_le_singleton K l c i a hci).trans (K.freq.le_thirteen h a)

/-- The bound covers every conventional alignment and every positive frequency vector. -/
theorem wrong_quartet_bound_no_allgap (K : ReversibleSemigroup) (l : QuartetLengths)
    (A : Alignment) (hf : Fits A) (hn : NoAllGapColumns A) :
    likelihood K l A ≤ 15 / 1024 := by
  have hl : PairStep.leftRow (projection A) = [0, 1] := by
    simpa [input, canonicalIndex] using (projection_left A).trans (hf 0)
  have hr : PairStep.rightRow (projection A) = [2, 3] := by
    simpa [input, canonicalIndex] using (projection_right A).trans (hf 2)
  rcases PairStep.thirteen_types_bound K.freq (projection A) hl hr with hcanon | hother
  · have hp := projectedScore_canonical K.freq A hcanon
    by_cases hsmall : ∃ a, K.freq.prob a ≤ 1 / 16
    · calc
        likelihood K l A ≤ projectedScore K.freq A := likelihood_le_projected K l A
        _ = pairedScore K.freq := hp
        _ ≤ 15 / 1024 := pairedScore_small K.freq hsmall
    · have hmin : ∀ a, 1 / 16 ≤ K.freq.prob a := by
        intro a
        apply le_of_not_gt
        intro ha
        exact hsmall ⟨a, ha.le⟩
      by_cases he : ∃ c ∈ A, c 0 = none ∧ c 2 = none
      · obtain ⟨c, hc, hc₀, hc₂⟩ := he
        have hb := likelihood_le_extra K l A (13 / 16) (by norm_num)
          ⟨c, hc, hc₀, hc₂, observed_site_bound K l hmin c (hn c hc)⟩
        calc
          likelihood K l A ≤ (13 / 16) * projectedScore K.freq A := hb
          _ = (13 / 16) * pairedScore K.freq := by rw [hp]
          _ ≤ (13 / 16) * (1 / 64) :=
            mul_le_mul_of_nonneg_left (pairedScore_le K.freq) (by norm_num)
          _ ≤ 15 / 1024 := by norm_num
      · have hlen : A.length = 2 := by
          calc
            A.length = (projection A).length :=
              (projection_length A (fun c hc hh => he ⟨c, hc, hh⟩)).symm
            _ = 2 := by rw [hcanon]; rfl
        obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp hlen
        exact two_column_bound K l hmin c d hf
  · calc
      likelihood K l A ≤ projectedScore K.freq A := likelihood_le_projected K l A
      _ = PairStep.score K.freq (projection A) := projectedScore_eq K.freq A
      _ ≤ 1 / 108 := hother
      _ ≤ 15 / 1024 := by norm_num

/-- Remove entirely gapped columns, without changing any observations. -/
def trim (A : Alignment) : Alignment := by
  classical
  exact A.filter (fun c => decide (FullColumn c))

theorem trim_cons_of_pos (c : Column) (A : Alignment)
    (h : FullColumn c) : trim (c :: A) = c :: trim A := by
  classical
  simp [trim, h]

theorem trim_cons_of_neg (c : Column) (A : Alignment)
    (h : ¬ FullColumn c) : trim (c :: A) = trim A := by
  classical
  simp [trim, h]

theorem trim_has_no_allgap (A : Alignment) : NoAllGapColumns (trim A) := by
  classical
  intro c hc
  have h : c ∈ A ∧ FullColumn c := by simpa [trim] using hc
  exact h.2

theorem trim_preserves_rows (A : Alignment) (i : Fin 4) : row (trim A) i = row A i := by
  classical
  unfold row trim
  rw [List.filterMap_filter]
  congr 1
  funext c
  by_cases hc : FullColumn c
  · simp [hc]
  · have hnone : c i = none := by
      by_contra h
      exact hc ⟨i, h⟩
    simp [hc, hnone]

theorem trim_preserves_likelihood (K : ReversibleSemigroup) (l : QuartetLengths)
    (A : Alignment) : likelihood K l (trim A) = likelihood K l A := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    by_cases hc : FullColumn c
    · rw [trim_cons_of_pos c A hc]
      simp only [likelihood, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
    · rw [trim_cons_of_neg c A hc, ih]
      have hnone : ∀ i, c i = none := by
        intro i
        by_contra h
        exact hc ⟨i, h⟩
      change likelihood K l A = site K l c * likelihood K l A
      rw [site_allgap K l c hnone, one_mul]

/-- Uniform likelihood bound over all alignments and all shared reversible Markov semigroups. -/
theorem wrong_quartet_bound (K : ReversibleSemigroup) (l : QuartetLengths)
    (A : Alignment) (hf : Fits A) : likelihood K l A ≤ 15 / 1024 := by
  rw [← trim_preserves_likelihood K l A]
  apply wrong_quartet_bound_no_allgap K l (trim A) _ (trim_has_no_allgap A)
  intro i
  exact (trim_preserves_rows A i).trans (hf i)

end GTRAlignment
