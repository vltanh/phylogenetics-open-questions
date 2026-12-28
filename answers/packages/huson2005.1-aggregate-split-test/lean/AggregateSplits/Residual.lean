module

public import AggregateSplits.Deviation
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem positive_exponential :
    (∫ x, Real.exp (w x/4) ∂stdNormal) = (1 + Real.sqrt 2)/2 := by
  have he : Integrable (fun x => Real.exp (x^2/4)) stdNormal := by
    by_contra h
    have hz := integral_undef h
    rw [square_exponential] at hz
    exact (show 0 < Real.sqrt 2 by positivity).ne' hz
  have hi : Integrable (fun x => Real.exp (w x/4)) stdNormal := by
    refine he.mono' (by fun_prop) (ae_of_all _ ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    rcases le_total 0 x with h|h
    · simp [w, max_eq_right h]
    · simp only [w, max_eq_left h]
      nlinarith [sq_nonneg x]
  have h := reflection _ (by fun_prop) hi
  have hp (x : ℝ) : Real.exp (w x/4) + Real.exp (w (-x)/4) = 1 + Real.exp (x^2/4) := by
    rcases le_total 0 x with h|h
    · simp [w, max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_comm]
    · simp [w, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  simp_rw [hp] at h
  rw [integral_add (integrable_const _) he, integral_const, probReal_univ, one_smul,
    square_exponential] at h
  linarith

theorem exponential_markov {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (r C : ℝ) (hp : 0 < C)
    (he : (∫ x, Real.exp (f x) ∂ν) = C) {A : Set Ω} (hf : ∀ x ∈ A, r ≤ f x) :
    prob ν A ≤ C * Real.exp (-r) := by
  have hi : Integrable (fun x => Real.exp (f x)) ν := by
    by_contra h
    exact hp.ne' (he.symm.trans (integral_undef h))
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
    (show A ⊆ {x | Real.exp r ≤ Real.exp (f x)} from
    fun x hx => Real.exp_le_exp.mpr (hf x hx))) (Real.exp_pos _).le) ?_
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    hi _).trans_eq he

theorem positive_upper (q : ℕ) (r : ℝ) :
    prob (positiveSquareLaw q) (Set.Ioi r) ≤ ((1 + Real.sqrt 2)/2)^q * Real.exp (-(r/4)) := by
  rw [prob, positiveSquareLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  refine exponential_markov (f := fun z => (∑ i, w (z i))/4) _ _ (by positivity) ?_ ?_
  · simp_rw [sum_div, Real.exp_sum]
    rw [gaussianScores, integral_fintype_prod_eq_prod (fun _ x => Real.exp (w x/4))]
    simp [positive_exponential, div_pow]
  · intro z hz
    change r < ∑ i, w (z i) at hz
    linarith

theorem retained_tail (family : CompletionFamily E) (s : ℕ) (hu : UniformCard family s)
    (r : ℝ) :
    prob (gaussianScores E) {z | ∃ S ∈ family, r < ∑ i ∈ S, w (z i)} ≤
      family.card * (((1 + Real.sqrt 2)/2)^s * Real.exp (-(r/4))) := by
  let A := fun S : Finset E => {z : E → ℝ | r < ∑ i ∈ S, w (z i)}
  have he : {z : E → ℝ | ∃ S ∈ family, r < ∑ i ∈ S, w (z i)} = ⋃ S ∈ family, A S := by
    ext z
    simp [A]
  rw [he]
  refine (measureReal_biUnion_finset_le family A).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun S hS => ?_
  have h := positive_upper S.card r
  rw [prob, positiveSquareLaw, ← subset_law S w w_measurable,
    Measure.map_apply (by fun_prop) measurableSet_Ioi, hu _ hS] at h
  exact h

omit [Fintype E] [DecidableEq E] in
theorem retained_bound (S : Finset E) (z ν : E → ℝ) (r d : ℝ)
    (hz : (∑ i ∈ S, w (z i)) ≤ r) (hd : (∑ i ∈ S, (ν i)^2) ≤ d) :
    (∑ i ∈ S, linearScore (ν i) (z i)) ≤ r + 2*Real.sqrt (d*r) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt S ν (fun i => max 0 (z i))
  have hp : 0 ≤ d := (sum_nonneg fun _ _ => sq_nonneg _).trans hd
  rw [Real.sqrt_mul hp]
  have hi := h.trans (mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt hz)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simp only [linearScore, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith

theorem residual_bound (family : CompletionFamily E) (hne : family.Nonempty) (μ ν z : E → ℝ)
    (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ μ i) (r d : ℝ)
    (hz : ∀ S ∈ family, (∑ i ∈ S, w (z i)) ≤ r)
    (hd : ∀ S ∈ family, (∑ i ∈ S, (ν i)^2) ≤ d) :
    (∑ i, linearScore (ν i) (z i)) ≤
      aggregate family (fun i => μ i + z i) + (r + 2*Real.sqrt (d*r)) := by
  obtain ⟨S, hs, hm, _⟩ := aggregate_min hne (fun i => μ i + z i)
  rw [hm, ← sum_sdiff (subset_univ S)]
  apply add_le_add _ (retained_bound S z ν r d (hz S hs) (hd S hs))
  exact sum_le_sum fun i _ => (score_le (hν i).1 (z i)).trans
    (w_mono (add_le_add_left (hν i).2 _))

end AggregateSplits
