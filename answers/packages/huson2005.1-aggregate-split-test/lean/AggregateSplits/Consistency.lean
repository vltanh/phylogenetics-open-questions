module

public import AggregateSplits.Power
public import AggregateSplits.Information
public import AggregateSplits.PairTail

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem coarse_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (n : ℕ) (hn : 4 ≤ n)
    (hd : Fintype.card E = diagonalCount n) (hu : UniformCard family (n - 3))
    (hc : family.card ≤ 4^n) (μ ν : E → ℝ) (hμ : ∀ e, ν e ≤ μ e)
    (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ 1) (α t a : ℝ) (hα : 0 < α)
    (calibrated : prob (positiveSquareLaw (excludedCount n)) (Set.Ioi t) = α)
    (ha : 0 < a)
    (hg : a ≤ Real.sqrt (2/Real.pi) * ((∑ i, ν i)/n) -
      (10 + 2*Real.sqrt 10 + Real.sqrt (5/(4*α)))) :
    1 - Real.exp (-((5/2)*(1 - Real.log 2)*(n:ℝ))) - 7/a^2 ≤
        prob (gaussianScores E) {z | t < aggregate family (fun i => μ i + z i)} := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : Real.sqrt (5*excludedCount n*(1-α)/(4*α)) ≤ Real.sqrt (5/(4*α)) * n := by
    rw [← Real.sqrt_sq hn'.le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hs := (count_ratio n hn).2.2
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hm : (Fintype.card E : ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast hd.trans_le (count_formula n hn).2.2.2
  have hv : 7 * (Fintype.card E : ℝ) / (7 * Fintype.card E + (a*n)^2) ≤ 7/a^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg a), Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
  rw [← neg_mul, ← neg_mul]
  refine (sub_le_sub le_rfl hv).trans (capped_power family hne n hn hd hu hc μ ν hμ hν _ _ _
    hα calibrated (by positivity) ?_)
  rw [le_sub_iff_add_le, ← mul_div_assoc, le_div_iff₀ hn'] at hg
  linarith [Nat.cast_nonneg (α := ℝ) (n-3)]

theorem dense_consistency (F : ∀ n : ℕ, CompletionFamily (Fin (diagonalCount n)))
    (μ ν : ∀ n : ℕ, Fin (diagonalCount n) → ℝ) (α : ℝ) (t : ℕ → ℝ) (hα : 0 < α)
    (hf : ∀ n, 4 ≤ n → (F n).Nonempty ∧ UniformCard (F n) (n-3) ∧ (F n).card ≤ 4^n)
    (hs : ∀ n i, 0 ≤ ν n i ∧ ν n i ≤ 1 ∧ ν n i ≤ μ n i)
    (hc : ∀ n, 4 ≤ n → prob (positiveSquareLaw (excludedCount n)) (Set.Ioi (t n)) = α)
    (hg : Tendsto (fun n => (∑ i, ν n i) / n) atTop atTop) :
    Tendsto (fun n => prob (gaussianScores (Fin (diagonalCount n)))
      {z | t n < aggregate (F n) (fun i => μ n i + z i)}) atTop (𝓝 1) := by
  let a := fun n => Real.sqrt (2/Real.pi) * ((∑ i, ν n i)/n) -
      (10 + 2*Real.sqrt 10 + Real.sqrt (5/(4*α)))
  have ha : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ _
    (hg.const_mul_atTop (by positivity : 0 < Real.sqrt (2/Real.pi)))
  have hd : 0 < (5/2:ℝ) * (1-Real.log 2) := by
    linarith [Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)]
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd)
  have hr : Tendsto (fun n => 7/(a n)^2) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (((tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp ha).inv_tendsto_atTop.const_mul (7:ℝ))
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).sub he).sub hr
  rw [sub_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [eventually_ge_atTop 4, ha.eventually (eventually_gt_atTop 0)] with n hn hx
  exact coarse_power (F n) (hf n hn).1 n hn (Fintype.card_fin _) (hf n hn).2.1 (hf n hn).2.2
    (μ n) (ν n) (fun i => (hs n i).2.2) (fun i => ⟨(hs n i).1, (hs n i).2.1⟩)
    α _ _ hα (hc n hn) hx le_rfl

theorem common_consistency (F : ∀ n : ℕ, CompletionFamily (Fin (diagonalCount n)))
    (τ : ℕ → ℝ) (α : ℝ) (t : ℕ → ℝ) (hα : 0 < α)
    (hf : ∀ n, 4 ≤ n → (F n).Nonempty ∧ UniformCard (F n) (n-3) ∧ (F n).card ≤ 4^n)
    (hs : ∀ n, 0 ≤ τ n)
    (hc : ∀ n, 4 ≤ n → prob (positiveSquareLaw (excludedCount n)) (Set.Ioi (t n)) = α)
    (hg : Tendsto (fun n : ℕ => (n:ℝ) * τ n) atTop atTop) :
    Tendsto (fun n => prob (gaussianScores (Fin (diagonalCount n)))
      {z | t n < aggregate (F n) (fun i => τ n + z i)}) atTop (𝓝 1) := by
  refine dense_consistency F (fun n _ => τ n) (fun n _ => min 1 (τ n)) _ _ hα hf
    (fun n _ => ⟨le_min zero_le_one (hs n), min_le_left _ _, min_le_right _ _⟩) hc ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop 6, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4*b)), hg.eventually (eventually_ge_atTop (4*b))] with n hn hm he
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2*(diagonalCount n:ℝ) = n*((n:ℝ)-3) := by
    have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) (count_formula n (by omega)).1
    push_cast [Nat.cast_sub (by omega : 3 ≤ n)] at h'
    exact h'
  have hb : 4*b ≤ (n:ℝ) * min 1 (τ n) := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (n:ℝ)), mul_one]
    exact le_min hm he
  rw [le_div_iff₀ (by linarith)]
  have hi : (n:ℝ)^2 ≤ 4*diagonalCount n := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right hi (le_min zero_le_one (hs n)),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]

theorem weak_shift (τ : ℕ → ℝ) (small : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 0))
    (test : ∀ n, (Fin (diagonalCount n) → ℝ) → ℝ)
    (hm : ∀ n, Measurable (test n)) (hb : ∀ n z, 0 ≤ test n z ∧ test n z ≤ 1) :
    Tendsto (fun n => |(∫ z, test n (fun i => z i + τ n) ∂gaussianScores (Fin (diagonalCount n))) -
      (∫ z, test n z ∂gaussianScores (Fin (diagonalCount n)))|) atTop (𝓝 0) := by
  have hs := small.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hs
  have hh : Tendsto (fun n => (diagonalCount n:ℝ)*(τ n)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (count_formula n hn).2.2.2) (sq_nonneg _)
  have hx := ((Real.continuous_exp.continuousAt.tendsto.comp hh).sub_const 1).sqrt
  rw [Real.exp_zero, sub_self, Real.sqrt_zero] at hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun n => ?_)
  simpa [Function.comp_def] using common_shift_bound (τ n) (test n) (hm n) (hb n)

end AggregateSplits
