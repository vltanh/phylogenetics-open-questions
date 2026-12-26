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

theorem strict_threshold_gap (q s f : ℝ) (h : Valid q s f) :
    0 < threshold false q s f ∧
      threshold false q s f < threshold true q s f := by
  sorry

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
  sorry

end HeterotachyDraft
