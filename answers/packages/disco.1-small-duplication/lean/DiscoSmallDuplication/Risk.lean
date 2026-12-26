module

public import DiscoSmallDuplication.Defs

open scoped Topology

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators

namespace DiscoSmallDuplication

/-- The Chebyshev and union-bound step, with the sample moments supplied.
The index consists of two rivals per four-species set. -/
theorem finite_locus_risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n m : Nat) (hm : 0 < m) (gap secondMoment : ℝ)
    (hGap : 0 < gap)
    (scores : Fin (2 * n.choose 4) → Ω → ℝ)
    (expected : Fin (2 * n.choose 4) → ℝ)
    (hMeasurable : ∀ j, Measurable (scores j))
    (hMean : ∀ j, (m : ℝ) * gap ≤ expected j)
    (hCenteredMoment : ∀ j, Integrable (fun ω => (scores j ω - expected j) ^ 2) P)
    (hSecond : ∀ j, (∫ ω, (scores j ω - expected j) ^ 2 ∂P) ≤ (m : ℝ) * secondMoment) :
    P.real {ω | ∃ j, scores j ω ≤ 0} ≤ scoreErrorBound n m gap secondMoment := by
  have bound (j : Fin (2 * n.choose 4)) :
      P.real {ω | scores j ω ≤ 0} ≤ secondMoment / ((m : ℝ) * gap ^ 2) := by
    let s := {ω | scores j ω ≤ 0}
    have hs : MeasurableSet s := measurableSet_le (hMeasurable j) measurable_const
    have hm' : 0 < (m : ℝ) * gap := by positivity
    have hi : s.indicator (fun _ => ((m : ℝ) * gap) ^ 2) ≤
        fun ω => (scores j ω - expected j) ^ 2 := by
      intro ω
      by_cases h : ω ∈ s
      · rw [Set.indicator_of_mem h]
        change scores j ω ≤ 0 at h
        apply sq_le_sq.mpr
        rw [abs_of_pos hm']
        exact le_trans (by linarith only [h, hMean j]) (neg_le_abs _)
      · rw [Set.indicator_of_notMem h]
        exact sq_nonneg _
    have ha := (integral_mono ((integrable_const _).indicator hs)
      (hCenteredMoment j) hi).trans (hSecond j)
    rw [integral_indicator_const _ hs, smul_eq_mul] at ha
    exact (le_div_iff₀ (sq_pos_of_pos hm')).mpr ha |>.trans_eq (by field_simp)
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun j _ => bound j)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, scoreErrorBound]
  ring

theorem centered_locus_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (X : Fin m → Ω → ℝ)
    (hSquare : ∀ i, MemLp (X i) 2 P)
    (hIndep : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (secondMoment : ℝ) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ secondMoment) :
    let S := fun ω => ∑ i, X i ω
    let a := ∫ ω, S ω ∂P
    Integrable (fun ω => (S ω - a) ^ 2) P ∧
      (∫ ω, (S ω - a) ^ 2 ∂P) ≤ (m : ℝ) * secondMoment := by
  intro S a
  have hs : MemLp S 2 P := memLp_finsetSum _ (fun i _ => hSquare i)
  refine ⟨(hs.sub (memLp_const a)).integrable_sq, ?_⟩
  unfold a
  rw [← variance_eq_integral hs.aemeasurable, show S = ∑ i, X i by ext z; simp [S],
    IndepFun.variance_sum (fun i _ => hSquare i) (fun _ _ _ _ h => hIndep h)]
  have h (i : Fin m) : Var[X i; P] ≤ secondMoment :=
    (variance_le_expectation_sq (hSquare i).aestronglyMeasurable).trans (hSecond i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem independent_locus_risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n m : ℕ) (hm : 0 < m) (gap secondMoment : ℝ)
    (hGap : 0 < gap) (X : Fin (2 * n.choose 4) → Fin m → Ω → ℝ)
    (hMeas : ∀ j i, Measurable (X j i))
    (hSquare : ∀ j i, MemLp (X j i) 2 P)
    (hIndep : ∀ j, Pairwise (fun i k => IndepFun (X j i) (X j k) P))
    (hMean : ∀ j i, gap ≤ ∫ ω, X j i ω ∂P)
    (hSecond : ∀ j i, (∫ ω, X j i ω ^ 2 ∂P) ≤ secondMoment) :
    P.real {ω | ∃ j, (∑ i, X j i ω) ≤ 0} ≤ scoreErrorBound n m gap secondMoment := by
  have h (j) := centered_locus_moment P m (X j) (hSquare j) (hIndep j) _ (hSecond j)
  refine finite_locus_risk P n m hm gap secondMoment hGap (fun j ω => ∑ i, X j i ω)
    (fun j => ∫ ω, ∑ i, X j i ω ∂P)
    (fun j => Finset.measurable_fun_sum _ fun i _ => hMeas j i) ?_
    (fun j => (h j).1) (fun j => (h j).2)
  intro j
  rw [integral_finsetSum _ (fun i _ => (hSquare j i).integrable (by norm_num))]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hMean j i)

/-- The eventual comparison step after the family strong law and score bound. -/
theorem eventual_dominance {Index : Type*} [Fintype Index]
    (averages actual : Nat → Index → ℝ) (limit : Index → ℝ)
    (hPositive : ∀ j, 0 < limit j)
    (hLower : ∀ m j, averages m j ≤ actual m j)
    (hLimit : ∀ j, Tendsto (fun m => averages m j) atTop (𝓝 (limit j))) :
    ∀ᶠ m in atTop, ∀ j, 0 < actual m j := by
  rw [Filter.eventually_all]
  intro j
  filter_upwards [(hLimit j).eventually (lt_mem_nhds (hPositive j))] with m hm
  exact lt_of_lt_of_le hm (hLower m j)

theorem iid_eventual_dominance {Ω Index : Type*} [MeasurableSpace Ω] [Fintype Index]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Index → ℕ → Ω → ℝ)
    (hInt : ∀ j, Integrable (X j 0) P)
    (hIndep : ∀ j, Pairwise (fun i k => IndepFun (X j i) (X j k) P))
    (hLaw : ∀ j i, IdentDistrib (X j i) (X j 0) P P)
    (hPositive : ∀ j, 0 < ∫ ω, X j 0 ω ∂P) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ j, ∀ actual : ℕ → ℝ,
      (∀ i < m, X j i ω ≤ actual i) → 0 < ∑ i ∈ Finset.range m, actual i := by
  have law := ae_all_iff.mpr fun j => strong_law_ae_real (X j) (hInt j) (hIndep j) (hLaw j)
  filter_upwards [law] with ω h
  let A := fun m j => (∑ i ∈ Finset.range m, X j i ω) / (m : ℝ)
  filter_upwards [eventual_dominance A A _ hPositive (fun _ _ => le_rfl) h] with m hm
  intro j actual hdom
  have pos : 0 < ∑ i ∈ Finset.range m, X j i ω := by
    by_contra! hn
    exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg m))) (hm j)
  exact pos.trans_le (Finset.sum_le_sum fun i hi => hdom i (Finset.mem_range.mp hi))

end DiscoSmallDuplication
