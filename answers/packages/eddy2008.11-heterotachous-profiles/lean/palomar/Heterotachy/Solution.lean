import Heterotachy.Model

open scoped BigOperators
open Filter

namespace HeterotachyDraft
open Heterotachy

theorem equal_single_position_marginals {n : ℕ} (s f : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) (i : Fin n) :
    (∑ x : Word n, if x b i then mixture s f x else 0) =
      ∑ x : Word n, if x b i then pooled s f x else 0 := by
  sorry

private theorem kl_positive {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) (hne : p ≠ q) : 0 < kl p q := by
  have a := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hp)
    (mt (div_eq_one_iff_eq hp.ne').mp hne.symm)) hp
  have b := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq') (sub_pos.mpr hp')))
    (sub_nonneg.mpr hp'.le)
  rw [Real.log_div hq.ne' hp.ne', mul_sub p (q / p) 1, mul_div_cancel₀ _ hp.ne'] at a
  rw [Real.log_div (sub_pos.mpr hq').ne' (sub_pos.mpr hp').ne',
    mul_sub (1-p) (_ / _) 1, mul_div_cancel₀ _ (sub_pos.mpr hp').ne'] at b
  unfold kl
  rw [Real.log_div hp.ne' hq.ne', Real.log_div (sub_pos.mpr hp').ne' (sub_pos.mpr hq').ne']
  linarith

theorem strict_threshold_gap (q s f : ℝ) (h : Valid q s f) :
    0 < threshold false q s f ∧
      threshold false q s f < threshold true q s f := by
  rcases h with ⟨hq, hfq, hsf, hs⟩
  let m := (s + f) / 2
  have hm : f < m := by unfold m; linarith
  have hm' : m < s := by unfold m; linarith
  have fp := hq.trans hfq
  have sp := fp.trans hsf
  have mp := fp.trans hm
  have q1 := hfq.trans (hsf.trans hs)
  have f1 := hsf.trans hs
  have m1 := hm'.trans hs
  refine ⟨kl_positive mp m1 hq q1 (hfq.trans hm).ne', ?_⟩
  have ident : kl s q + kl f q - 2 * kl m q = kl s m + kl f m := by
    simp only [kl, Real.log_div sp.ne' hq.ne', Real.log_div fp.ne' hq.ne',
      Real.log_div mp.ne' hq.ne', Real.log_div sp.ne' mp.ne', Real.log_div fp.ne' mp.ne',
      Real.log_div (sub_pos.mpr hs).ne' (sub_pos.mpr q1).ne',
      Real.log_div (sub_pos.mpr f1).ne' (sub_pos.mpr q1).ne',
      Real.log_div (sub_pos.mpr m1).ne' (sub_pos.mpr q1).ne',
      Real.log_div (sub_pos.mpr hs).ne' (sub_pos.mpr m1).ne',
      Real.log_div (sub_pos.mpr f1).ne' (sub_pos.mpr m1).ne']
    unfold m
    ring
  change kl m q < (kl s q + kl f q) / 2
  linarith [kl_positive sp hs mp m1 hm'.ne', kl_positive fp f1 mp m1 hm.ne]

theorem ranking_below_threshold (q s f : ℝ) (h : Valid q s f) (full : Bool)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (a : ℝ)
    (halpha : Tendsto (logSize m) atTop (nhds a))
    (hsmall : a < threshold full q s f)
    (r : (n : ℕ) → Rule n (m n)) (hr : ∀ n, IsRule (r n))
    (hscore : ∀ n, RanksBy (r n) (score full q s f)) :
    Tendsto (fun n => success q s f (r n)) atTop (nhds 1) := by
  sorry

theorem arbitrary_rules_above_full_threshold (q s f : ℝ) (h : Valid q s f)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (a : ℝ)
    (halpha : Tendsto (logSize m) atTop (nhds a))
    (hlarge : threshold true q s f < a)
    (r : (n : ℕ) → Rule n (m n)) (hr : ∀ n, IsRule (r n)) :
    Tendsto (fun n => success q s f (r n)) atTop (nhds 0) := by
  sorry

theorem pooled_rules_above_threshold (q s f : ℝ) (h : Valid q s f)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (a : ℝ)
    (halpha : Tendsto (logSize m) atTop (nhds a))
    (hlarge : threshold false q s f < a)
    (r : (n : ℕ) → Rule n (m n)) (hr : ∀ n, IsRule (r n))
    (hpool : ∀ n, UsesTotals (r n)) :
    Tendsto (fun n => success q s f (r n)) atTop (nhds 0) := by
  sorry

theorem critical_ranking_curve (q s f : ℝ) (h : Valid q s f) (full : Bool)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (β : ℝ)
    (hscale : Tendsto (centeredLogSize m q s f full) atTop (nhds β))
    (r : (n : ℕ) → Rule n (m n)) (hr : ∀ n, IsRule (r n))
    (hscore : ∀ n, RanksBy (r n) (score full q s f)) :
    Tendsto (fun n => success q s f (r n)) atTop
      (nhds (1 - normalCDF (β / sd full q s f))) := by
  sorry

theorem forecast_from_closer_branch (μ t₀ t₁ : ℝ) (h₀ : 0 < t₀) :
    forecast (matchAt μ t₀) (t₁ / t₀) = matchAt μ t₁ := by
  unfold forecast matchAt
  rw [show 2 * ((1 + Real.exp (-2 * μ * t₀)) / 2) - 1 = Real.exp (-2 * μ * t₀) by ring,
    ← Real.exp_mul, mul_assoc, mul_div_cancel₀ _ h₀.ne']

end HeterotachyDraft
