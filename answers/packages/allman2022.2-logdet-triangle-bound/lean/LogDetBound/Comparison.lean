module

public import LogDetBound.Ranges

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

theorem pair_separation [Nontrivial ι] (R : Rate ι) (s t : ℝ) (h : s < t) :
    pairSite R t ≠ pairSite R s := by
  have hu := transition_unit R s
  have hx : transition R t = transition R (t-s) * transition R s := by
    rw [← transition_compose,sub_add_cancel]
  intro he
  have he' : pairSite R (t-s) = diagonal R.π := by
    apply ((Matrix.isUnit_conjTranspose _).mpr hu).mul_left_cancel
    apply hu.mul_right_cancel
    unfold pairSite at he ⊢
    rw [hx,Matrix.transpose_mul] at he
    simpa only [Matrix.mul_assoc,Matrix.conjTranspose_eq_transpose_of_trivial] using he
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  have hp := pair_positive R _ (sub_pos.mpr h) i j
  rw [he',diagonal_apply_ne _ hij] at hp
  exact lt_irrefl _ hp

theorem pair_comparison (R : Rate ι) (s t : ℝ) (h : s ≤ t) :
    (pairSite R s - pairSite R t).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.sub
    (isHermitian_iff_isSymm.mpr (pair_symmetric R s))
    (isHermitian_iff_isSymm.mpr (pair_symmetric R t))) ?_
  intro x
  rw [star_trivial,sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr (pair_monotone R s t h x)

omit [DecidableEq ι] in
theorem average_trace (μ : Measure Ω) (F : Ω → Mat ι)
    (h : ∀ i j, Integrable (fun ω => F ω i j) μ) :
    Integrable (fun ω => (F ω).trace) μ ∧
      (average μ F).trace = ∫ ω, (F ω).trace ∂μ := by
  exact ⟨integrable_finsetSum _ (fun i _ => h i i),
    (integral_finsetSum _ (fun i _ => h i i)).symm⟩

theorem average_pair_positive (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → Rate ι) (s : Ω → ℝ) (h : ∀ i j, Integrable (fun ω => pairSite (R ω) (s ω) i j) μ) :
    (average μ (fun ω => pairSite (R ω) (s ω))).PosDef := by
  apply symmetric_positive
  · ext i j
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      congrArg (fun M => M i j) (pair_symmetric (R ω) (s ω)))
  intro x hx
  obtain ⟨hi,he⟩ := average_bilinear μ (fun ω => pairSite (R ω) (s ω)) h x x
  rw [he]
  exact average_strict μ _ hi (fun ω => pair_strict (R ω) (s ω) x hx)

theorem average_pair_order [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → Rate ι) (s t : Ω → ℝ)
    (hs : ∀ i j, Integrable (fun ω => pairSite (R ω) (s ω) i j) μ)
    (ht : ∀ i j, Integrable (fun ω => pairSite (R ω) (t ω) i j) μ)
    (h : ∀ ω, s ω ≤ t ω) (hp : 0 < μ {ω | s ω < t ω}) :
    rises (average μ (fun ω => pairSite (R ω) (t ω)))
      (average μ (fun ω => pairSite (R ω) (s ω))) := by
  let A := fun ω => pairSite (R ω) (s ω)
  let B := fun ω => pairSite (R ω) (t ω)
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
      ((average_pair_positive μ R s hs).isHermitian.sub
        (average_pair_positive μ R t ht).isHermitian)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub]
    apply sub_nonneg.mpr
    obtain ⟨ha,ea⟩ := average_bilinear μ A hs x x
    obtain ⟨hb,eb⟩ := average_bilinear μ B ht x x
    change bilinear (average μ B) x x ≤ bilinear (average μ A) x x
    rw [ea,eb]
    exact integral_mono hb ha (fun ω => pair_monotone _ _ _ (h ω) x)
  intro he
  obtain ⟨ha,ea⟩ := average_trace μ A hs
  obtain ⟨hb,eb⟩ := average_trace μ B ht
  have ht' : 0 < ∫ ω, (A ω).trace - (B ω).trace ∂μ := by
    apply (integral_pos_iff_support_of_nonneg _ (ha.sub hb)).mpr
    · apply lt_of_lt_of_le hp
      apply measure_mono
      intro ω hω
      change (A ω).trace - (B ω).trace ≠ 0
      rw [← Matrix.trace_sub]
      intro hz
      have hx := (pair_comparison (R ω) _ _ (h ω)).trace_eq_zero_iff.mp hz
      exact pair_separation (R ω) _ _ hω (sub_eq_zero.mp hx).symm
    · intro ω
      change 0 ≤ (A ω).trace - (B ω).trace
      simpa only [Matrix.trace_sub] using (pair_comparison (R ω) _ _ (h ω)).trace_nonneg
  rw [integral_sub ha hb,← ea,← eb,show average μ B = average μ A from he,sub_self] at ht'
  exact lt_irrefl _ ht'

end

end LogDetBound
