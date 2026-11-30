import MLRegions.Defs

namespace MLRegions
open scoped BigOperators
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

private def coordinateGap (q r : ℝ) : ℝ :=
  r - q + q * Real.log q - q * Real.log r

private theorem coordinateGap_nonneg (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 < q → 0 < r) : 0 ≤ coordinateGap q r := by
  by_cases hz : q = 0
  · simpa [coordinateGap, hz] using hr
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hrp := hs hqp
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hrp hqp)) hq
    rw [Real.log_div hrp.ne' hqp.ne'] at hlog
    have heq : q * (r / q) = r := by field_simp
    unfold coordinateGap
    nlinarith only [hlog, heq]

private theorem coordinateGap_pos (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 < q → 0 < r) (hne : q ≠ r) : 0 < coordinateGap q r := by
  by_cases hz : q = 0
  · have hrp : 0 < r := lt_of_le_of_ne hr (by simpa [hz] using hne)
    simpa [coordinateGap, hz] using hrp
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hrp := hs hqp
    have hratio : r / q ≠ 1 := by
      intro he
      have he' : r = q := (div_eq_one_iff_eq hqp.ne').mp he
      exact hne he'.symm
    have hlog := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hrp hqp) hratio) hqp
    rw [Real.log_div hrp.ne' hqp.ne'] at hlog
    have heq : q * (r / q) = r := by field_simp
    unfold coordinateGap
    nlinarith only [hlog, heq]

private theorem coordinateGap_sum (q r : Vector ι)
    (hq : Probability q) (hr : Probability r) :
    (∑ i, coordinateGap (q i) (r i)) = Score q q - Score q r := by
  simp only [coordinateGap, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hq.2, hr.2, Score]
  ring

/-- Gibbs' inequality, including zero coordinates on either side. -/
theorem self_score_max (q r : Vector ι) (hq : Probability q) (hr : Probability r)
    (hs : FiniteAt q r) : Score q r ≤ Score q q := by
  have hn : 0 ≤ ∑ i, coordinateGap (q i) (r i) :=
    Finset.sum_nonneg (fun i _ => coordinateGap_nonneg _ _ (hq.1 i) (hr.1 i) (hs i))
  rw [coordinateGap_sum q r hq hr] at hn
  linarith

theorem self_score_strict (q r : Vector ι) (hq : Probability q) (hr : Probability r)
    (hs : FiniteAt q r) (hne : q ≠ r) : Score q r < Score q q := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ r i := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  have hn : 0 < ∑ j, coordinateGap (q j) (r j) := Finset.sum_pos'
    (fun j _ => coordinateGap_nonneg _ _ (hq.1 j) (hr.1 j) (hs j))
    ⟨i, Finset.mem_univ i, coordinateGap_pos _ _ (hq.1 i) (hr.1 i) (hs i) hi⟩
  rw [coordinateGap_sum q r hq hr] at hn
  linarith

theorem model_point_optimal {M : Set (Vector ι)} (hM : ValidModel M)
    {q : Vector ι} (hq : q ∈ M) : Optimal M q q := by
  refine ⟨hM q hq, hq, (fun _ hi => hi), ?_⟩
  intro r hr hs
  exact self_score_max q r (hM q hq) (hM r hr) hs

theorem model_point_strict {M : Set (Vector ι)} (hM : ValidModel M)
    {q : Vector ι} (hq : q ∈ M) : StrictOptimal M q q := by
  refine ⟨model_point_optimal hM hq, ?_⟩
  intro r hr hne hs
  exact self_score_strict q r (hM q hq) (hM r hr) hs (Ne.symm hne)

end
end MLRegions
