module

public import AggregateSplits.SiteDefs
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {l : ℕ} {X : Fin l → Ω → E → ℝ} {μ : E → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem observation_mgf (hl : 0 < l) (h : siteModel P X μ) (e : E) (t : ℝ) :
    Integrable (fun z => Real.exp (t*(average X z e - μ e))) P ∧
      (∫ z, Real.exp (t*(average X z e - μ e)) ∂P) ≤ Real.exp (t^2/(8*l)) := by
  let f := fun (i : Fin l) z => X i z e - μ e
  have hi : iIndepFun f P := h.2.1.comp (fun _ y => y e - μ e) (fun _ => by fun_prop)
  have hg (i : Fin l) : HasSubgaussianMGF (f i) ((1/2)^2) P := by
    have hb := hasSubgaussianMGF_of_mem_Icc (h.1 i).eval.aemeasurable (h.2.2.1 i e)
    simpa [f, h.2.2.2 i e] using hb
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hi (s := univ) (c := fun _ => (1/2)^2)
    (fun i _ => hg i)
  have he (z : Ω) : t * (average X z e - μ e) = (t/l) * ∑ i, f i z := by
    simp only [average, f, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [he]
  refine ⟨hs.integrable_exp_mul _, (hs.mgf_le _).trans_eq ?_⟩
  congr 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  field_simp
  ring

omit [DecidableEq E] in
theorem site_confidence {E Ω : Type*} [Fintype E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l)
    (X : Fin l → Ω → E → ℝ) (μ : E → ℝ) (h : siteModel P X μ)
    (a : E → ℝ) (ha : weightsOn a) (t B : ℝ) (hB : 0 < B) :
    prob P {z | B < potential a t (average X z) μ} ≤
      2 * Real.exp (t^2/(8*l)) / B := by
  let g := fun e s z => Real.exp (s*(average X z e - μ e))
  let f := fun e z => a e * (g e t z + g e (-t) z)
  have hi (e : E) : Integrable (f e) P :=
    (((observation_mgf hl h e t).1.add (observation_mgf hl h e (-t)).1).const_mul _)
  have hp (e : E) : (∫ z, f e z ∂P) ≤ a e * (2 * Real.exp (t^2/(8*l))) := by
    unfold f
    rw [integral_const_mul, integral_add (f := g e t) (g := g e (-t))
      (observation_mgf hl h e t).1 (observation_mgf hl h e (-t)).1, two_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (observation_mgf hl h e t).2 ?_) (ha.1 e)
    simpa [g] using (observation_mgf hl h e (-t)).2
  let F := fun z => potential a t (average X z) μ
  have hm : Integrable F P := integrable_finsetSum univ fun i _ => hi i
  have hn : 0 ≤ᵐ[P] F := ae_of_all _ fun _ => sum_nonneg fun i _ =>
    mul_nonneg (ha.1 i) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [le_div_iff₀ hB, mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono
    (show {z | B < F z} ⊆ {z | B ≤ F z} from fun z h => (show B < F z from h).le)) hB.le).trans
    ((mul_meas_ge_le_integral_of_nonneg hn hm B).trans ?_)
  change (∫ z, ∑ i, f i z ∂P) ≤ _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine (sum_le_sum (fun i _ => hp i)).trans_eq ?_
  rw [← sum_mul, ha.2, one_mul]

omit [DecidableEq E] in
theorem adaptive_budget {E : Type*} [Fintype E] (a b x y : E → ℝ) (C t B r : ℝ)
    (hb : weightsOn b) (hc : 0 ≤ C) (ht : 0 < t) (hload : ∀ i, b i ≤ C*a i)
    (hB : potential a t x y ≤ B) (hr : C*B ≤ Real.exp (t*r)) :
    discrepancy b x y ≤ r := by
  have hj := convexOn_exp.map_sum_le (p := fun i => t*|x i - y i|)
    (fun i _ => hb.1 i) hb.2 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [← mul_le_mul_iff_right₀ ht, ← Real.exp_le_exp, discrepancy, mul_sum]
  have he (i : E) : t * (b i * |x i-y i|) = b i * (t*|x i-y i|) := by ring
  simp_rw [he]
  refine hj.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left hB hc).trans hr))
  rw [potential, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul (hload i) ?_ (Real.exp_pos _).le ((hb.1 i).trans (hload i))
  rcases le_total 0 (x i-y i) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

omit [DecidableEq E] in
theorem linear_interval {E : Type*} [Fintype E] (a x y M : E → ℝ) (C t B r s : ℝ)
    (hs : 0 < s) (hc : 0 ≤ C) (ht : 0 < t) (hn : ∑ i, |M i| = s)
    (hload : ∀ i, |M i| ≤ s*(C*a i))
    (hB : potential a t x y ≤ B) (hr : C*B ≤ Real.exp (t*r)) :
    |(∑ i, M i * x i) - ∑ i, M i * y i| ≤ s*r := by
  let b := fun i => |M i|/s
  have hb : weightsOn b :=
    ⟨fun _ => by unfold b; positivity, by unfold b; rw [← sum_div, hn, div_self hs.ne']⟩
  have hg := adaptive_budget _ _ _ _ _ _ _ _ hb hc ht
    (fun i => (div_le_iff₀ hs).mpr ((hload i).trans_eq (mul_comm _ _))) hB hr
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hg hs.le))
  rw [discrepancy, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul]
  unfold b
  field_simp
  exact le_rfl

end AggregateSplits
