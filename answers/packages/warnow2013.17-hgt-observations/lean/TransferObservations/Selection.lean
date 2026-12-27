module
public import TransferObservations.Support
public import TransferObservations.Concentration

@[expose] public noncomputable section
namespace TransferObservations
open MeasureTheory ProbabilityTheory Finset

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

lemma support_meas (t : ℝ) (c : A) : Measurable (support t c) :=
  measurable_one.indicator Metric.isClosed_closedBall.measurableSet

omit [MeasurableSpace A] [BorelSpace A] in
lemma support_bounds (t : ℝ) (c x : A) : support t c x ∈ Set.Icc (0:ℝ) 1 := by
  unfold support
  by_cases h : x ∈ {y | dist y c ≤ 2*t}
  · rw [Set.indicator_of_mem h]; simp
  rw [Set.indicator_of_notMem h]; simp

omit [MeasurableSpace Ω] [MeasurableSpace A] [BorelSpace A] in
lemma support_event (t : ℝ) (c : A) (X : Ω → A) :
    (fun ω => support t c (X ω)) = {ω | dist (X ω) c ≤ 2*t}.indicator (1 : Ω → ℝ) := by
  funext ω
  by_cases h : dist (X ω) c ≤ 2*t <;> simp [support,Set.indicator,h]

/-- Theorem 5, compare the score of a distant proposal to an accurate pilot. -/
theorem supportGap (X Y : Ω → A) (a b c : A) (t q β r : ℝ) (hm : Measurable X)
    (ha : q ≤ μ.real {ω | Y ω = a})
    (hn : μ.real {ω | t < dist (X ω) (Y ω)} ≤ β)
    (hc : μ.real {ω | dist (Y ω) c ≤ 3*t} ≤ r) (hb : dist a b ≤ t) :
    (∫ ω, support t c (X ω) - support t b (X ω) ∂μ) ≤ -(q - 2*β - r) := by
  have m (v : A) : MeasurableSet {ω | dist (X ω) v ≤ 2*t} :=
    hm (Metric.isClosed_closedBall (x := v) (ε := 2*t)).measurableSet
  have low : q ≤ μ.real {ω | dist (X ω) b ≤ 2*t} + β := by
    refine ha.trans (le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add le_rfl hn)))
    intro ω e
    change Y ω = a at e
    by_cases u : t < dist (X ω) (Y ω)
    · exact Or.inr u
    exact Or.inl (show dist (X ω) b ≤ 2*t by
      rw [e] at u
      linarith [dist_triangle (X ω) a b])
  have high : μ.real {ω | dist (X ω) c ≤ 2*t} ≤ r + β := by
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hc hn))
    intro ω e
    change dist (X ω) c ≤ 2*t at e
    by_cases u : t < dist (X ω) (Y ω)
    · exact Or.inr u
    exact Or.inl (show dist (Y ω) c ≤ 3*t by
      rw [dist_comm] at u
      linarith [dist_triangle (Y ω) (X ω) c])
  have int (v : A) : Integrable (fun ω => support t v (X ω)) μ := by
    rw [support_event]
    exact (integrable_const (1:ℝ)).indicator (m v)
  rw [integral_sub (int c) (int b),support_event,support_event,
    integral_indicator_one (m c),integral_indicator_one (m b)]
  linarith

/-- Theorem 5, uniform validation risk conditional on a fixed list of proposals. -/
theorem selectClose {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (X Y : Fin N → Ω → A) (a : A) (C : ι → A) (b : ι) (t q β r : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (ha : ∀ i, q ≤ μ.real {ω | Y i ω = a})
    (hn : ∀ i, μ.real {ω | t < dist (X i ω) (Y i ω)} ≤ β)
    (hc : ∀ j, 3*t < dist a (C j) → ∀ i, μ.real {ω | dist (Y i ω) (C j) ≤ 3*t} ≤ r)
    (hb : dist a (C b) ≤ t) (hp : 0 < q - 2*β - r) :
    μ.real {ω | ∃ j, 3*t < dist a (C j) ∧
      (∑ i, support t (C b) (X i ω)) ≤ ∑ i, support t (C j) (X i ω)} ≤
        Fintype.card ι * Real.exp (-(N:ℝ) * (q - 2*β - r)^2 / 2) := by
  apply union_estimate (fun j => {ω | 3*t < dist a (C j) ∧
    (∑ i, support t (C b) (X i ω)) ≤ ∑ i, support t (C j) (X i ω)})
  intro j
  by_cases far : 3*t < dist a (C j)
  · let f (x : A) := support t (C j) x - support t (C b) x
    have mf : Measurable f := (support_meas _ _).sub (support_meas _ _)
    have ih : iIndepFun (fun i => f ∘ X i) μ :=
      hi.comp (γ := fun _ => ℝ) (fun _ => f) (fun _ => mf)
    have bd (i : Fin N) : ∀ᵐ ω ∂μ, f (X i ω) ∈ Set.Icc (-1:ℝ) 1 := by
      filter_upwards with ω
      obtain ⟨l,u⟩ := support_bounds t (C j) (X i ω)
      obtain ⟨l',u'⟩ := support_bounds t (C b) (X i ω)
      unfold f
      constructor <;> linarith
    have he (i : Fin N) : (∫ ω, f (X i ω) ∂μ) ≤ -(q - 2*β - r) :=
      supportGap _ (Y i) a _ _ _ _ _ _ (hm i) (ha i) (hn i) (hc j far i) hb
    apply le_trans _ (margin_tail hN ih (fun i => (mf.comp (hm i)).aemeasurable) bd he hp)
    refine measureReal_mono ?_
    rintro ω ⟨_,h⟩
    simpa only [Set.mem_ofPred_eq,Function.comp_apply,f,sum_sub_distrib,sub_nonneg] using h
  simp [far,(Real.exp_pos _).le]

end TransferObservations
