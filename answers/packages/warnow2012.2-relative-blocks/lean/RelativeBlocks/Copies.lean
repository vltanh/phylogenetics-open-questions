module
public import RelativeBlocks.Data
public import RelativeBlocks.Error
public import RelativeBlocks.Drift

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma copies_map {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure Ω} {X : ℕ → Ω → E} (h : independentCopies μ X) (f : E → F)
    (hf : Measurable f) : independentCopies μ (fun i w => f (X i w)) :=
  ⟨h.1.comp (fun _ => f) (fun _ => hf), fun i => (h.2 i).comp hf⟩

lemma family_of_copies {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {v : ℝ} (h : independentCopies μ X)
    (hl : MemLp (X 0) 4 μ) (hc : (∫ w, X 0 w ∂μ) = 0)
    (hv : (∫ w, X 0 w ^ 2 ∂μ) = v) :
    families μ X v (∫ w, X 0 w ^ 4 ∂μ) :=
  ⟨h.1, fun i => (h.2 i).memLp_iff.mpr hl, fun i => (h.2 i).integral_eq.trans hc,
    fun i => ((h.2 i).comp (u := fun x => x ^ 2) (by fun_prop)).integral_eq.trans hv,
    fun i => ((h.2 i).comp (u := fun x => x ^ 4) (by fun_prop)).integral_eq.le⟩

lemma pair_families {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} {a d c : ℝ} (h : pairLaw μ X Y a d c) :
    ∃ F G H, families μ X a F ∧ families μ Y d G ∧ families μ (X+Y) (a+d+2*c) H := by
  obtain ⟨hi,hx,hy,h0,h1,h2,h3,h4⟩ := h
  refine ⟨_,_,(∫ w, (X+Y) 0 w ^ 4 ∂μ), family_of_copies (copies_map hi Prod.fst measurable_fst) hx h0 h2,
    family_of_copies (copies_map hi Prod.snd measurable_snd) hy h1 h3, ?_⟩
  have hh : independentCopies μ (X+Y) :=
    copies_map hi (fun z => z.1+z.2) (by fun_prop)
  have hx' : MemLp (X 0) 2 μ := hx.mono_exponent (by norm_num)
  have hy' : MemLp (Y 0) 2 μ := hy.mono_exponent (by norm_num)
  refine family_of_copies hh (hx.add hy) ?_ ?_
  · simp only [Pi.add_apply]
    rw [integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num)),h0,h1,add_zero]
  · have hmul : Integrable (fun w => X 0 w * Y 0 w) μ := hx'.integrable_mul hy'
    have he (w) : (X 0 w + Y 0 w)^2 = X 0 w ^ 2 + Y 0 w ^ 2 + 2*(X 0 w * Y 0 w) := by ring
    simp only [Pi.add_apply,he]
    rw [integral_add (hx'.integrable_sq.fun_add hy'.integrable_sq) (hmul.const_mul 2),
      integral_add hx'.integrable_sq hy'.integrable_sq,integral_const_mul,h2,h3,h4]

lemma observed_drift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} {m : ℝ}
    (hP : signModel μ P Y) (h : lengthLaw μ P m) :
    ∀ᶠ p in highProb μ, ∀ i ≤ p.1, |(P i p.2:ℝ) - m*i| ≤ driftRadius p.1 := by
  obtain ⟨hc,hl,hm⟩ := h
  let X := fun i w => increment P i w - m
  have hX : independentCopies μ X := copies_map hc (fun x => x-m) (by fun_prop)
  have hmeas (j) : Measurable (P j) := (measurable_pi_iff.mp (hP.2.1 j)) ⟨j,by omega⟩
  have hmeas' (i) : Measurable (X i) := by
    unfold X increment
    have hm' (i) : Measurable (fun w => (P i w : ℝ)) :=
      (measurable_of_countable (f := fun n : ℕ => (n:ℝ))).comp (hmeas i)
    exact ((hm' _).sub (hm' _)).sub measurable_const
  have hl' (i) : MemLp (X i) 2 μ :=
    (hX.2 i).memLp_iff.mpr (hl.sub (memLp_const m))
  have h0 (i) : (∫ w, X i w ∂μ) = 0 := by
    rw [(hX.2 i).integral_eq]
    simp only [X]
    rw [integral_sub (hl.integrable (by norm_num)) (integrable_const m),hm]
    simp
  refine length_drift P m X hmeas' hX.1 (fun i => (hl' i).integrable (by norm_num))
    (fun i => (hl' i).integrable_sq) h0 (∫ w, X 0 w ^ 2 ∂μ)
    (fun i => ((hX.2 i).comp (u := fun x => x^2) (by fun_prop)).integral_eq.le) ?_
  intro i w
  simp only [partialLength,X,increment,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [← sum_sub_distrib,sum_range_sub (fun j => (P j w:ℝ)),(hP.1 w).1]
  push_cast
  ring

end RelativeBlocksProof
