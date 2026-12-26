module

public import LongIndelLength.Model

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

open ProbabilityTheory
open scoped NNReal

private theorem centered_class {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (X : Fin m → Ω → ℝ) (h : independentClass P X) :
    HasSubgaussianMGF (fun ω => ∑ i, (X i ω - ∫ x, X i x ∂P)) (m / 4 : ℝ≥0) P := by
  have hind := h.1.comp (γ := fun _ => ℝ) (fun i x => x - ∫ z, X i z ∂P)
    (fun _ => measurable_id.sub_const _)
  have hmgf (i : Fin m) (_ : i ∈ univ) :
      HasSubgaussianMGF (fun ω => X i ω - ∫ z, X i z ∂P) ((‖(1:ℝ)-0‖₊/2)^2) P :=
    hasSubgaussianMGF_of_mem_Icc (h.2.1 i) (h.2.2 i)
  have he := HasSubgaussianMGF.sum_of_iIndepFun hind
    (c := fun _ => (‖(1:ℝ)-0‖₊/2)^2) hmgf
  have hconst : (∑ _ : Fin m, (‖(1:ℝ)-0‖₊/2)^2) = (m/4 : ℝ≥0) := by
    apply NNReal.eq
    simp
    ring
  rwa [hconst] at he

private theorem subg_enlarge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {c d : ℝ≥0} (h : HasSubgaussianMGF X c P)
    (hle : (c : ℝ) ≤ (d : ℝ)) : HasSubgaussianMGF X d P := by
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  gcongr

private theorem subg_two_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c P)
    (z : ℝ) (hz : 0 ≤ z) :
    P.real {x | z ≤ |X x|} ≤ 2 * Real.exp (-z^2/(2 * (c : ℝ))) := by
  rw [two_mul]
  apply le_trans _ (add_le_add (h.measure_ge_le hz) (h.neg.measure_ge_le hz))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro x hx
  change z ≤ |X x| at hx
  exact le_abs.mp hx

/-- Concentration for the alternating classes of a fixed increasing matching. -/
theorem path_frequency_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T) (obs : Ω → ℝ) (center u : ℝ)
    (hu : 0 ≤ u) (h : pathFrequency P T obs center) :
    P.real {ω | u ≤ |center - obs ω|} ≤ 2 * Real.exp (-(T : ℝ)*u^2) := by
  obtain ⟨m, n, hm, X, Y, hX, hY, hsum, hmean⟩ := h
  have hmgf := (centered_class P X hX).add (centered_class P Y hY)
  have hle : (((NNReal.sqrt (m/4) + NNReal.sqrt (n/4))^2 : ℝ≥0) : ℝ) ≤ ((T/2 : ℝ≥0) : ℝ) := by
    rw [← hm]
    push_cast
    have h₁ : 0 ≤ (m:ℝ)/4 := by positivity
    have h₂ : 0 ≤ (n:ℝ)/4 := by positivity
    nlinarith [sq_nonneg (Real.sqrt ((m:ℝ)/4) - Real.sqrt ((n:ℝ)/4)),
      Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  have ht := subg_two_sided (subg_enlarge hmgf hle) (T*u) (by positivity)
  have hpos : 0 < (T:ℝ) := by positivity
  rw [show -((T:ℝ)*u)^2 / (2 * ((T/2 : ℝ≥0) : ℝ)) = -(T:ℝ)*u^2 by
    push_cast; field_simp] at ht
  apply le_trans _ ht
  refine measureReal_mono ?_
  intro ω hω
  have hle' := mul_le_mul_of_nonneg_left (show u ≤ |center - obs ω| from hω) hpos.le
  rw [abs_sub_comm, ← abs_of_pos hpos, ← abs_mul, mul_sub, hsum, hmean] at hle'
  simpa only [Set.mem_ofPred_eq, abs_of_pos hpos, sum_sub_distrib, add_sub_add_comm] using hle'

/-- Independent homology indicators give the full Hoeffding exponent. -/
theorem true_frequency_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T) (obs : Ω → ℝ) (center u : ℝ)
    (hu : 0 ≤ u) (X : Fin T → Ω → ℝ) (hind : independentClass P X)
    (hsum : ∀ ω, T * obs ω = ∑ i, X i ω)
    (hmean : T * center = ∑ i, ∫ x, X i x ∂P) :
    P.real {ω | u ≤ |center - obs ω|} ≤ 2 * Real.exp (-2*T*u^2) := by
  have ht := subg_two_sided (centered_class P X hind) (T*u) (by positivity)
  have hpos : 0 < (T:ℝ) := by positivity
  rw [show -((T:ℝ)*u)^2 / (2 * ((T/4 : ℝ≥0) : ℝ)) = -2*T*u^2 by
    push_cast; field_simp; ring] at ht
  apply le_trans _ ht
  refine measureReal_mono ?_
  intro ω hω
  have hle := mul_le_mul_of_nonneg_left (show u ≤ |center - obs ω| from hω) hpos.le
  rw [abs_sub_comm, ← abs_of_pos hpos, ← abs_mul, mul_sub, hsum, hmean] at hle
  simpa only [Set.mem_ofPred_eq, abs_of_pos hpos, sum_sub_distrib] using hle

end LongIndelLengthProof
