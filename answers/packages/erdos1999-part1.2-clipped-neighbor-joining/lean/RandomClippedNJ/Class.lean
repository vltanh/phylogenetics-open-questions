module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem separated_class_bound {X : Type} [Fintype X]
    (R closeDeviation : ℝ) (K n : ℕ) (m : X → ℕ) (deviation : X → ℝ)
    (hR : 0 ≤ R) (hn : 1 ≤ n) (hK : Fintype.card X ≤ K)
    (hsize : (∑ c, m c) ≤ n) (hclose : |closeDeviation| ≤ R * K)
    (hfar : ∀ c, |deviation c| ≤ R * Real.sqrt (3 * (m c : ℝ) * Real.log n)) :
    |closeDeviation + ∑ c, deviation c| / n ≤ rowTolerance n K R := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le hn'
  have pos := Real.log_nonneg hn'
  have size : ∑ i, (m i : ℝ) ≤ n := by exact_mod_cast hsize
  have card : (Fintype.card X : ℝ) ≤ K := by exact_mod_cast hK
  have root : (∑ i, Real.sqrt (3 * (m i : ℝ) * Real.log n)) / n ≤
      Real.sqrt (3 * K * Real.log n / n) := by
    have cs := Real.sum_sqrt_mul_sqrt_le
      (f := fun i => 3 * (m i : ℝ) * Real.log n) (g := fun _ => (1 : ℝ))
      univ (fun _ => by positivity) (fun _ => zero_le_one)
    simp only [Real.sqrt_one,mul_one,sum_const,nsmul_eq_mul,card_univ,← sum_mul,← mul_sum] at cs
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (pow_pos np 2)]
    refine (pow_le_pow_left₀ (by positivity) cs 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (3 * (n : ℝ) * Real.log n) * K := by gcongr
      _ = _ := by field_simp
  have bound := (abs_sum_le_sum_abs deviation univ).trans
    (sum_le_sum fun i _ => hfar i)
  rw [← mul_sum] at bound
  refine (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hclose bound)) np.le).trans ?_
  unfold rowTolerance
  rw [add_div, mul_div_assoc, mul_div_assoc, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left root hR)

theorem terminal_error_budget (n L r : ℕ) (minLength γ : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hg : 0 < γ)
    (hr : Real.log L + (2 + γ) * Real.log n ≤ minLength * r) :
    (n : ℝ) ^ 2 * L * Real.exp (-minLength * r) ≤ Real.rpow (n : ℝ) (-γ) := by
  let _ := hg
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have lp : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  change _ ≤ (n : ℝ) ^ (-γ)
  rw [Real.rpow_def_of_pos np, ← Real.exp_log (mul_pos (pow_pos np 2) lp),
    Real.log_mul (pow_pos np 2).ne' lp.ne', Real.log_pow, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  linarith

theorem shorter_pair_wins {X : Type} [Fintype X]
    (d : X → X → ℝ) (i j k l : X) (μ ε : ℝ)
    (hn : 3 ≤ Fintype.card X)
    (hrow : ∀ x, |averageRow d x - μ| ≤ ε)
    (hgap : (4 * ε * Fintype.card X) / ((Fintype.card X : ℝ) - 2) <
      d k l - d i j) :
    score d i j < score d k l := by
  have size : 3 ≤ (Fintype.card X : ℝ) := by exact_mod_cast hn
  have np : 0 < (Fintype.card X : ℝ) := by linarith
  have den : 0 < (Fintype.card X : ℝ) - 2 := by linarith
  have rows (x : X) : (μ-ε) * Fintype.card X ≤ ∑ t, d x t ∧
      ∑ t, d x t ≤ (μ+ε) * Fintype.card X := by
    have h := abs_le.mp (hrow x)
    unfold averageRow at h
    exact ⟨(le_div_iff₀ np).mp (by linarith), (div_le_iff₀ np).mp (by linarith)⟩
  rw [div_lt_iff₀ den] at hgap
  unfold score
  refine lt_of_mul_lt_mul_right ?_ den.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ den.ne',div_mul_cancel₀ _ den.ne']
  linarith only [hgap,(rows i).1,(rows j).1,(rows k).2,(rows l).2]

theorem failure_probability_limit (wrong badRows badShortPairs absentFringe : ℕ → ℝ)
    (hwrong : ∀ n, wrong n ≤ 1)
    (hunter : ∀ᶠ n in atTop,
      1 - (badRows n + badShortPairs n + absentFringe n) ≤ wrong n)
    (hrows : Tendsto badRows atTop (nhds 0))
    (hpairs : Tendsto badShortPairs atTop (nhds 0))
    (hfringe : Tendsto absentFringe atTop (nhds 0)) :
    Tendsto wrong atTop (nhds 1) := by
  have low := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hrows.add hpairs).add hfringe)
  rw [add_zero, add_zero, sub_zero] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds hunter
    (Eventually.of_forall hwrong)

end RandomClippedNJ
