import MedianObstruction.Extension

namespace MedianObstruction

/-- These are the source paper's canonical projections, not merely arbitrary fitted points. -/
theorem best_fit_canonical {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) (i : Fin 5) :
    CanonicalProjection (embed H k (down s)) (embed H k (left s))
      (fullSample H k h r s i) (embed H k (bestFit r s i)) := by
  refine ⟨(![-h, 0, 0, -r, -s] : Fin 5 → ℝ) i,
    (![-h, -r, -s, 0, 0] : Fin 5 → ℝ) i,
    (![h, 0, 0, 0, 0] : Fin 5 → ℝ) i, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;>
      norm_num [fullSample, sample, embed, center, down, left] <;> linarith
  · refine ⟨(![0, 1, 1, 0, 0] : Fin 5 → Fin 6) i, ?_⟩
    fin_cases i <;> norm_num [fullSample, sample, embed, center, down, left] <;> ring
  · intro j
    fin_cases i <;> fin_cases j <;>
      norm_num [fullSample, sample, embed, center, down, left] <;> linarith
  · refine ⟨(![5, 5, 5, 1, 1] : Fin 5 → Fin 6) i, ?_⟩
    fin_cases i <;> norm_num [fullSample, sample, embed, center, down, left] <;> ring
  · intro j
    fin_cases i <;> fin_cases j <;> dsimp [embed, bestFit, down, left] <;>
      simp only [max_def] <;> split_ifs <;> linarith

theorem centered_fit_canonical {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) (i : Fin 5) :
    CanonicalProjection (embed H k (down s)) (embed H k (-s, -h))
      (fullSample H k h r s i) (embed H k (centeredFit h r s i)) := by
  refine ⟨(![-h, 0, 0, -r, -s] : Fin 5 → ℝ) i,
    (![0, h - r, h - s, 0, 0] : Fin 5 → ℝ) i, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;>
      norm_num [fullSample, sample, embed, center, down, left] <;> linarith
  · refine ⟨(![0, 1, 1, 0, 0] : Fin 5 → Fin 6) i, ?_⟩
    fin_cases i <;> norm_num [fullSample, sample, embed, center, down, left] <;> ring
  · intro j
    fin_cases i <;> fin_cases j <;>
      norm_num [fullSample, sample, embed, center, down, left] <;> linarith
  · refine ⟨(![5, 5, 5, 1, 1] : Fin 5 → Fin 6) i, ?_⟩
    fin_cases i <;> norm_num [fullSample, sample, embed, center, down, left] <;> ring
  · intro j
    fin_cases i <;> fin_cases j <;> dsimp [embed, centeredFit, center, down, left] <;>
      simp only [max_def] <;> split_ifs <;> linarith

lemma canonical_extend {ι : Type*} {u v x y : Dissimilarity}
    (hc : CanonicalProjection u v x y)
    (hu : u 1 = x 1) (hv : v 1 = x 1) (hy : y 1 = x 1) (B : ι → ℝ) :
    CanonicalProjection (extend u B) (extend v B) (extend x B) (extend y B) := by
  obtain ⟨a, b, c, ha, ⟨ia, hia⟩, hb, ⟨ib, hib⟩, he⟩ := hc
  have han : a ≤ 0 := by have h := ha 1; rw [hu] at h; simpa using h
  have hbn : b ≤ 0 := by have h := hb 1; rw [hv] at h; simpa using h
  have hnorm : max a b + c = 0 := by
    have h := he 1
    rw [hu, hv, hy] at h
    have hm : max (x 1 + a) (x 1 + b) = max a b + x 1 := by
      simpa [add_comm] using max_shift a b (x 1)
    rw [hm] at h
    linarith
  refine ⟨a, b, c, ?_, ⟨.inl ia, hia⟩, ?_, ⟨.inl ib, hib⟩, ?_⟩
  · intro i
    rcases i with i | i
    · exact ha i
    · simpa [extend] using han
  · intro i
    rcases i with i | i
    · exact hb i
    · simpa [extend] using hbn
  · intro i
    rcases i with i | i
    · exact he i
    · change B i = max (B i + a) (B i + b) + c
      have hm : max (B i + a) (B i + b) = max a b + B i := by
        simpa [add_comm] using max_shift a b (B i)
      rw [hm]
      linarith

theorem extended_best_fit_canonical {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (B : ι → ℝ) (i : Fin 5) :
    CanonicalProjection (extend (embed H k (down s)) B) (extend (embed H k (left s)) B)
      (extend (fullSample H k h r s i) B) (extend (embed H k (bestFit r s i)) B) := by
  apply canonical_extend (best_fit_canonical hh hr hrs H k i) _ _ _ B
  all_goals simp [fullSample, embed]

theorem extended_centered_fit_canonical {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (B : ι → ℝ) (i : Fin 5) :
    CanonicalProjection (extend (embed H k (down s)) B) (extend (embed H k (-s, -h)) B)
      (extend (fullSample H k h r s i) B) (extend (embed H k (centeredFit h r s i)) B) := by
  apply canonical_extend (centered_fit_canonical hh hr hrs H k i) _ _ _ B
  all_goals simp [fullSample, embed]

end MedianObstruction
