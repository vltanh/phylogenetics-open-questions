module

public import AggregateSplits.Moments

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem offset_square {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (hX : MemLp X 2 ν) (c : ℝ) :
    ∫ x, (X x - c)^2 ∂ν = Var[X; ν] + ((∫ x, X x ∂ν) - c)^2 := by
  have he (x : Ω) : (X x - c)^2 = (X^2) x - 2*c*X x + c^2 := by simp only [Pi.pow_apply]; ring
  have h2 : Integrable (X^2) ν := hX.integrable_sq
  have h1 := (hX.integrable (by norm_num)).const_mul (2*c)
  simp_rw [he]
  rw [integral_add (f := fun x => (X^2) x - 2*c*X x) (h2.sub h1) (integrable_const _), integral_sub h2 h1, integral_const_mul,
    integral_const, probReal_univ, one_smul, variance_eq_sub hX]
  ring

theorem one_sided {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (hX : MemLp X 2 ν) {A : Set Ω} (b v : ℝ) (hb : 0 < b)
    (hv : Var[X; ν] ≤ v)
    (hA : (∀ x ∈ A, X x + b ≤ ∫ y, X y ∂ν) ∨ (∀ x ∈ A, (∫ y, X y ∂ν) + b ≤ X x)) :
    prob ν A ≤ v / (v + b^2) := by
  have hn := (variance_nonneg X ν).trans hv
  let a := v/b
  have ha : 0 ≤ a := div_nonneg hn hb.le
  let m := ∫ y, X y ∂ν
  obtain ⟨c, hc, hd⟩ : ∃ c : ℝ, (m-c)^2 = a^2 ∧ ∀ x ∈ A, (b+a)^2 ≤ (X x - c)^2 := by
    rcases hA with hl|hr
    · refine ⟨m+a, by ring, ?_⟩
      intro x hx
      have h : X x + b ≤ m := hl x hx
      rw [← neg_sq (X x - _)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · refine ⟨m-a, by ring, ?_⟩
      intro x hx
      have h : m + b ≤ X x := hr x hx
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hi : Integrable (fun x => (X x-c)^2) ν := (hX.sub (memLp_const c)).integrable_sq
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => sq_nonneg _)) hi ((b+a)^2)
  have h' : (b+a)^2 * prob ν A ≤ v + a^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
      (show A ⊆ {x | (b+a)^2 ≤ (X x-c)^2} from fun x hx => hd x hx)) (sq_nonneg _)) (h.trans ?_)
    rw [offset_square hX c, show (∫ y, X y ∂ν) = m from rfl, hc]
    exact add_le_add_left hv _
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (b+a)^2)]
  refine h'.trans_eq ?_
  unfold a
  field_simp
  ring

omit [DecidableEq E] in
theorem score_sum (f : E → ℝ → ℝ) (hf : ∀ i, MemLp (f i) 2 stdNormal) :
    MemLp (fun z => ∑ i, f i (z i)) 2 (gaussianScores E) ∧
    (∫ z, ∑ i, f i (z i) ∂gaussianScores E) = ∑ i, ∫ x, f i x ∂stdNormal ∧
    Var[fun z => ∑ i, f i (z i); gaussianScores E] = ∑ i, Var[f i; stdNormal] := by
  have h (i : E) : MemLp (fun z => f i (z i)) 2 (gaussianScores E) :=
    (hf i).comp_measurePreserving (coord i)
  refine ⟨memLp_finsetSum _ (fun i _ => h i), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (h i).integrable (by norm_num))]
    refine sum_congr rfl fun i _ => ?_
    have ha : AEStronglyMeasurable (f i) ((gaussianScores E).map (fun z => z i)) := by
      rw [(coord i).map_eq]
      exact (hf i).aestronglyMeasurable
    have he := integral_map (coord i).measurable.aemeasurable ha
    rw [(coord i).map_eq] at he
    exact he.symm
  · have he := variance_sum_pi (μ := fun _ : E => stdNormal) hf
    have he' : (∑ i, fun z : E → ℝ => f i (z i)) = fun z => ∑ i, f i (z i) :=
      funext fun z => Finset.sum_apply _ _ _
    rw [he'] at he
    exact he

theorem quantile_bound (q : ℕ) (α t : ℝ) (hα : 0 < α)
    (hc : prob (positiveSquareLaw q) (Set.Ioi t) = α) :
    t ≤ q/2 + Real.sqrt (5*q*(1-α)/(4*α)) := by
  obtain ⟨hX, hm, hv⟩ := score_sum (fun _ : Fin q => w) (fun _ => w_Lp)
  simp only [w_moments.1, w_variance, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm hv
  rw [prob, positiveSquareLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi] at hc
  by_cases ht : t ≤ (q:ℝ)/2
  · exact ht.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hb : 0 < t-(q:ℝ)/2 := by linarith
  have h : α ≤ ((q:ℝ)*(5/4)) / (q*(5/4) + (t-q/2)^2) := by
    rw [← hc]
    refine one_sided hX _ _ hb hv.le (Or.inr ?_)
    intro x hx
    change t < ∑ i, w (x i) at hx
    rw [hm]
    linarith
  rw [le_div_iff₀ (by positivity)] at h
  rw [← sub_le_iff_le_add']
  refine le_trans (b := Real.sqrt ((t-(q:ℝ)/2)^2)) ?_ (Real.sqrt_le_sqrt ?_)
  · rw [Real.sqrt_sq hb.le]
  · rw [le_div_iff₀ (by positivity)]
    linarith

def linearScore (μ x : ℝ) := w x + 2 * μ * max 0 x

theorem score_le {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    linearScore μ x ≤ w (μ + x) := by
  rcases le_total 0 x with h|h
  · simp only [linearScore, w, max_eq_right h, max_eq_right (add_nonneg hμ h)]
    nlinarith [sq_nonneg μ]
  · simp [linearScore, w, max_eq_left h]

theorem score_Lp (μ : ℝ) : MemLp (linearScore μ) 2 stdNormal :=
  w_Lp.add (positive_Lp.const_mul (2*μ))

theorem score_mean (μ : ℝ) :
    (∫ x, linearScore μ x ∂stdNormal) = 1/2 + Real.sqrt (2/Real.pi) * μ := by
  unfold linearScore
  rw [integral_add (w_Lp.integrable (by norm_num))
    ((positive_Lp.integrable (by norm_num)).const_mul _), integral_const_mul, w_moments.1,
    ← positive_mean]
  ring

theorem score_variance (μ : ℝ) :
    Var[linearScore μ; stdNormal] ≤ 3 + 4*μ^2 := by
  rw [variance_eq_sub (score_Lp μ)]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  have hg := (w_Lp.integrable_sq.const_mul 2).add
    ((w_Lp.integrable (by norm_num)).const_mul (8*μ^2))
  refine (integral_mono (f := (linearScore μ)^2) (g := fun x => 2*w x^2 + 8*μ^2*w x)
    (score_Lp μ).integrable_sq hg ?_).trans_eq ?_
  · intro x
    simp only [Pi.pow_apply, linearScore, w]
    nlinarith only [sq_nonneg ((max 0 x)^2 - 2*μ*max 0 x)]
  · rw [integral_add (w_Lp.integrable_sq.const_mul 2)
      ((w_Lp.integrable (by norm_num)).const_mul (8*μ^2)), integral_const_mul, integral_const_mul,
      w_moments.1, w_moments.2]
    ring

end AggregateSplits
