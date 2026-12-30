module

public import AggregateSplits.Power
public import AggregateSplits.Pair
public import AggregateSplits.Shift

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem shifted_normal_tail (u τ : ℝ) :
    (gaussianReal τ 1).real (Set.Ioi u) = 1 - normalCDF (u-τ) := by
  have he : gaussianReal τ 1 = stdNormal.map (fun x => x+τ) := by
    simp [stdNormal, gaussianReal_map_add_const]
  have hs : (fun x : ℝ => x+τ) ⁻¹' Set.Ioi u = Set.Ioi (u-τ) := by
    ext x
    simp [sub_lt_iff_lt_add]
  rw [he, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi, hs]
  exact normal_tail _

theorem tail_shift (u τ R : ℝ) (hτ : 0 ≤ τ) (hR : 0 ≤ R) :
    1 - normalCDF (u-τ) ≤ Real.exp (τ*R) * (1 - normalCDF u + Real.exp (-(R^2/2))) := by
  have hs : Set.Ioi u ⊆ Set.Ioc u R ∪ Set.Ioi R := by
    intro x hx
    rcases le_or_gt x R with h|h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr h
  have h1 : (gaussianReal τ 1).real (Set.Ioc u R) ≤ Real.exp (τ*R) * (1 - normalCDF u) := by
    have hi : Integrable (ratio τ) stdNormal := by
      by_contra h
      have he := ratio_mean τ
      rw [integral_undef h] at he
      norm_num at he
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
      ← ratio_mass _ _ measurableSet_Ioc, ← normal_tail]
    refine le_trans (setIntegral_mono_on hi.integrableOn
      (integrableOn_const (C := Real.exp (τ*R))) measurableSet_Ioc ?_) ?_
    · intro x hx
      rw [ratio, Real.exp_le_exp]
      exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left hx.2 hτ)
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (measureReal_mono Set.Ioc_subset_Ioi_self) (Real.exp_pos _).le
  have h2 : (gaussianReal τ 1).real (Set.Ioi R) ≤ Real.exp (τ*R) * Real.exp (-(R^2/2)) := by
    refine (exponential_markov (f := fun x => R*x) (ν := gaussianReal τ 1)
      (A := Set.Ioi R) (R^2) _ (Real.exp_pos _) (gaussian_mgf τ R) ?_).trans_eq ?_
    · exact fun x h => by rw [sq]; exact mul_le_mul_of_nonneg_left (le_of_lt h) hR
    · rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
  rw [← shifted_normal_tail, mul_add]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))

theorem count_ratio (n : ℕ) (hn : 4 ≤ n) :
    0 < excludedCount n ∧
    ((n-3:ℕ):ℝ) ≤ (4/n) * excludedCount n ∧ (excludedCount n : ℝ) ≤ (n:ℝ)^2 := by
  obtain ⟨hm, he, hs, hh⟩ := count_formula n hn
  refine ⟨by omega, ?_, ?_⟩
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    norm_cast
    rw [mul_comm, ← hm]
    omega
  · exact_mod_cast (show excludedCount n ≤ n^2 by omega)

theorem log_bounds (p : ℝ) (hp : 0 < p) (q : ℕ) :
    q * (1-p) ≤ -Real.log (p^q) ∧ -Real.log (p^q) * p ≤ q * (1-p) := by
  rw [Real.log_pow]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
      (Nat.cast_nonneg (α := ℝ) q)]
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    have h' := mul_le_mul_of_nonneg_right h hp.le
    rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul] at h'
    nlinarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) q)]

theorem truncated_tail (u τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (hn : 4 ≤ n) :
    excludedCount n * (1 - normalCDF (u-τ)) ≤
      Real.exp (Real.sqrt 6*(τ*Real.sqrt (Real.log n))) *
        (excludedCount n * (1 - normalCDF u) + 1/n) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let R := Real.sqrt 6 * Real.sqrt (Real.log n)
  have he : Real.exp (-(R^2/2)) = ((n:ℝ)^3)⁻¹ := by
    rw [Real.exp_neg, show R^2/2 = (3:ℕ)*Real.log n by
      unfold R
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Real.log_nonneg (by linarith))]
      push_cast
      ring, Real.exp_natCast_mul, Real.exp_log hp]
  have hq : (excludedCount n : ℝ) * ((n:ℝ)^3)⁻¹ ≤ 1/n := by
    calc
      _ ≤ (n:ℝ)^2 * ((n:ℝ)^3)⁻¹ := mul_le_mul_of_nonneg_right (count_ratio n hn).2.2 (by positivity)
      _ = _ := by field_simp
  have h := tail_shift u τ R hτ (by unfold R; positivity)
  rw [he, show τ*R = Real.sqrt 6*(τ*Real.sqrt (Real.log n)) by unfold R;ring] at h
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (excludedCount n))).trans ?_
  rw [mul_left_comm, mul_add (↑(excludedCount n):ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hq _) (Real.exp_pos _).le

theorem power_diff (a p : ℝ) (ha : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ 1) (q : ℕ) :
    p^q - a^q ≤ q * (p-a) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : a^q ≤ 1 := pow_le_one₀ ha (hap.trans hp)
    have h2 : a^q ≤ p^q := pow_le_pow_left₀ ha hap _
    rw [pow_succ, pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hap),
      mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h2)]

end AggregateSplits
