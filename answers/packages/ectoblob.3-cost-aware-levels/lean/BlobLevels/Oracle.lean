module

public import BlobLevels.Sample

@[expose] public noncomputable section

open BlobLevels Finset MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace BlobLevelsProof

lemma schedule_oracle {m : ℕ} {Ω Z I Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Fintype Z] [MeasurableSingletonClass Z] [Fintype I] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : 0 < m) (X : Fin m → Ω → Z) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (loss : I → Z → Levels → ℝ) (risk : I → Levels → ℝ)
    (hl : ∀ h z u, loss h z u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i h u, (∫ ω, loss h (X i ω) u ∂μ) = risk h u)
    (q : Q → Proposal m Z) (t : ℝ) (ht : 0 ≤ t) (w : I → ℝ) (hw : ∀ h, 0 ≤ w h)
    (u : Ω → I → Levels) (v : I → Levels)
    (hc : ∀ ω h, ∃ j, u ω h = (q j).atSample (fun i => X i ω))
    (he : ∀ ω, (∑ h, w h * empirical (fun i => X i ω) (loss h) (u ω h)) ≤
      ∑ h, w h * empirical (fun i => X i ω) (loss h) (v h)) :
    μ.real {ω | (∑ h, w h * risk h (v h)) + (2*t + 2/(m:ℝ)) * (∑ h, w h) <
      ∑ h, w h * risk h (u ω h)} ≤
      2 * Fintype.card I * (Fintype.card Q + 1 : ℝ) * Real.exp (-2 * (m:ℝ) * t^2) := by
  let pred := fun (h : I) (a : Levels) (ω : Ω) =>
    |risk h a - empirical (fun i => X i ω) (loss h) a|
  let bad : I × Option Q → Set Ω := fun p => match p.2 with
    | none => {ω | t ≤ pred p.1 (v p.1) ω}
    | some j => {ω | t + 2/(m:ℝ) ≤ pred p.1 ((q j).atSample (fun i => X i ω)) ω}
  have hbad (p : I × Option Q) :
      μ.real (bad p) ≤ 2 * Real.exp (-2 * (m:ℝ) * t^2) := by
    obtain ⟨h,_|j⟩ := p
    · let f := fun z => loss h z (v h)
      have hid := hi.comp (γ := fun _ => ℝ) (fun _ => f) (fun _ => measurable_of_finite _)
      change μ.real {ω | t ≤ |risk h (v h) - (∑ i, f (X i ω)) / (m:ℝ)|} ≤ _
      simpa only [div_one] using mean_tail μ hm (fun i ω => f (X i ω))
        (fun i => (measurable_of_finite f).comp (hx i)) hid 1 t (risk h (v h)) one_pos ht
        (fun _ _ => hl h _ _) (fun i => hr i h _)
    exact proposal_bound μ hm X hx hi (loss h) (risk h) (hl h) (fun i => hr i h) (q j) t ht
  refine (measureReal_mono (s₂ := ⋃ p, bad p) ?_ (measure_ne_top μ _)).trans
    ((measureReal_iUnion_fintype_le bad).trans ((sum_le_sum (fun p _ => hbad p)).trans_eq ?_))
  · intro ω hω
    by_contra hn
    have hok (p : I × Option Q) : ω ∉ bad p := fun h => hn (Set.mem_iUnion.mpr ⟨p,h⟩)
    let R := fun h a => empirical (fun i => X i ω) (loss h) a
    have hup : (∑ h, w h * risk h (u ω h)) ≤
        ∑ h, (w h * R h (u ω h) + (t+2/(m:ℝ))*w h) := by
      apply sum_le_sum
      intro h _
      obtain ⟨j,hj⟩ := hc ω h
      have hu : pred h (u ω h) ω < t+2/(m:ℝ) := by
        rw [hj]
        exact lt_of_not_ge (hok (h,some j))
      have hw' := mul_le_mul_of_nonneg_left (abs_lt.mp hu).2.le (hw h)
      unfold R pred at *
      linarith
    have hlo : (∑ h, w h * R h (v h)) ≤
        ∑ h, (w h * risk h (v h) + t*w h) := by
      apply sum_le_sum
      intro h _
      have hv : pred h (v h) ω < t := lt_of_not_ge (hok (h,none))
      have hw' := mul_le_mul_of_nonneg_left (abs_lt.mp hv).1.le (hw h)
      unfold R pred at *
      linarith
    rw [sum_add_distrib,← mul_sum] at hup hlo
    simp only [Set.mem_ofPred_eq] at hω
    apply hω.not_ge
    unfold R at hup hlo
    linarith [he ω]
  simp
  ring

end BlobLevelsProof
