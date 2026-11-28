import Mathlib

namespace AncestralLineages
open MeasureTheory Filter Set Topology
open scoped BigOperators

noncomputable def gammaTail (x : ℝ) : ℝ := (1+x)*Real.exp (-x)

theorem gammaTail_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gammaTail x ∧ gammaTail x ≤ 1 := by
  unfold gammaTail
  constructor
  · positivity
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]

/-- Gamma(2,1) survival averaged over the quantile of a uniform birth rank. -/
theorem gamma_uniform_tail (x : ℝ) (hx : 0 ≤ x) :
    ∫ u in Ioc (0:ℝ) 1, gammaTail (x/u) = Real.exp (-x) := by
  let f := fun u : ℝ => u * Real.exp (-x/u)
  have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt f (gammaTail (x/u)) u := by
    have h0 := hu.1.ne'
    have hh := (hasDerivAt_id u).mul (((hasDerivAt_const u (-x)).div (hasDerivAt_id u) h0).exp)
    convert hh using 1
    simp [gammaTail,neg_div]
    field_simp [h0]; ring
  have hint : IntervalIntegrable (fun u : ℝ => gammaTail (x/u)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply (integrable_const (μ := volume.restrict (Ioc (0:ℝ) 1)) (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold gammaTail; fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a:= (0:ℝ)) (b:=1))] with u hu
      have h := gammaTail_bounds (div_nonneg hx hu.1.le)
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hleft : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_nonneg (show 0≤y from hy.le) (Real.exp_pos _).le
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      exact mul_le_of_le_one_right hy'.le (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hy'.le))
  have hr : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := norm_num)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hint hleft hr
  simpa [intervalIntegral.integral_of_le zero_le_one, f] using hh

/-- Exact integral representation of a uniformly chosen index 1,...,n. -/
theorem ceil_average (n : ℕ) (hn : 0 < n) (g : ℕ → ℝ) :
    (∫ u in Ioc (0:ℝ) 1, g ⌈(n:ℝ)*u⌉₊) = (∑ j ∈ Finset.range n, g (j+1))/(n:ℝ) := by
  let a := fun j : ℕ => (j:ℝ)/n
  let f := fun u : ℝ => g ⌈(n:ℝ)*u⌉₊
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have hab (j : ℕ) : a j ≤ a (j+1) := by dsimp [a]; gcongr; exact_mod_cast Nat.le_succ j
  have piece (j : ℕ) (u : ℝ) (hu : u ∈ Ioc (a j) (a (j+1))) : f u = g (j+1) := by
    apply congrArg g
    apply Nat.le_antisymm
    · apply Nat.ceil_le.mpr
      simpa [a,mul_comm] using (le_div_iff₀ np).mp hu.2
    · apply Nat.lt_ceil.mpr
      simpa [a,mul_comm] using (div_lt_iff₀ np).mp hu.1
  have hint (j : ℕ) : IntervalIntegrable f volume (a j) (a (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hab j)]
    exact (integrable_const (μ := volume.restrict (Ioc (a j) (a (j+1)))) (g (j+1))).congr
      (ae_restrict_iff' measurableSet_Ioc |>.mpr (ae_of_all _ fun u hu => (piece j u hu).symm))
  have hval (j : ℕ) : (∫ u in a j..a (j+1), f u) = (g (j+1))/(n:ℝ) := by
    rw [← intervalIntegral.integral_congr_ae (g := f) (f := fun _ => g (j+1))
      (ae_of_all _ fun u hu => (piece j u (uIoc_of_le (hab j) ▸ hu)).symm),
      intervalIntegral.integral_const]
    simp only [a,Nat.cast_add,Nat.cast_one,smul_eq_mul]
    field_simp
  have hh := intervalIntegral.sum_integral_adjacent_intervals (n := n) (fun j _ => hint j)
  simp_rw [hval] at hh
  simpa [a,f,np.ne',intervalIntegral.integral_of_le zero_le_one,Finset.sum_div] using hh.symm

theorem mixing_limit (x : ℝ) (hx : 0 ≤ x) (g : ℕ → ℕ → ℝ)
    (bounded : ∀ n j, 0 ≤ g n j ∧ g n j ≤ 1)
    (fixed : ∀ u ∈ Ioc (0:ℝ) 1,
      Tendsto (fun n : ℕ => g n ⌈(n:ℝ)*u⌉₊) atTop (𝓝 (gammaTail (x/u)))) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,g n (j+1))/(n:ℝ)) atTop (𝓝 (Real.exp (-x))) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hh := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n u => g n ⌈(n:ℝ)*u⌉₊) (f := fun u => gammaTail (x/u)) (fun _ => (1:ℝ))
    (fun n => ((measurable_of_countable (g n)).comp (Nat.measurable_ceil.comp (by fun_prop))).aestronglyMeasurable)
    (integrable_const 1) (fun n => ae_of_all _ fun u => by
      have h := bounded n ⌈(n:ℝ)*u⌉₊; simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => fixed u hu))
  rw [show (∫ u, gammaTail (x/u) ∂μ) = _ from gamma_uniform_tail x hx] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ceil_average n hn (g n)

end AncestralLineages
