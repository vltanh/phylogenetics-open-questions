module
public import EPARateScalerFocus.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace EPARateScalerFocus
open Finset Filter
open scoped Classical

private lemma floor_shift {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (c d : Rate → ℤ) (k : ℤ) (h : ∀ r, c r + k ≤ d r) :
    floorCount c + k ≤ floorCount d := by
  refine Finset.le_inf' univ_nonempty d fun r hr => ?_
  exact (add_le_add_left (inf'_le c hr) k).trans (h r)

theorem effective_range {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (cap : ℕ) (c d : Rate → ℤ) (m M : ℤ)
    (errors : ∀ r, m ≤ d r - c r ∧ d r - c r ≤ M) (r : Rate) :
    m ≤ effective cap d r - effective cap c r ∧
      effective cap d r - effective cap c r ≤ M := by
  have low := floor_shift c d m (fun i => by have := errors i; omega)
  have high := floor_shift d c (-M) (fun i => by have := errors i; omega)
  specialize errors r
  unfold effective
  omega

theorem capped_log_bounds {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (scaled : Rate → ℝ) (c d : Rate → ℤ) (m M : ℤ)
    (hs : 1 < scale) (hn : ∀ r, 0 ≤ scaled r) (hp : 0 < ∑ r, scaled r)
    (errors : ∀ r, m ≤ d r - c r ∧ d r - c r ≤ M) :
    -(M : ℝ) * Real.log scale ≤
      Real.log (cappedSite scale cap scaled d) - Real.log (cappedSite scale cap scaled c) ∧
    Real.log (cappedSite scale cap scaled d) - Real.log (cappedSite scale cap scaled c) ≤
      -(m : ℝ) * Real.log scale := by
  have sp := zero_lt_one.trans hs
  have pos (e : Rate → ℤ) : 0 < cappedSite scale cap scaled e := by
    have ex : ∃ i, 0 < scaled i := by
      by_contra! h
      exact hp.not_ge (sum_nonpos fun i _ => h i)
    obtain ⟨i,hi⟩ := ex
    unfold cappedSite recoveredSite
    exact sum_pos' (fun r _ => mul_nonneg (hn r) (zpow_pos sp _).le)
      ⟨i, mem_univ i, mul_pos hi (zpow_pos sp _)⟩
  have bound (x y : Rate → ℤ) (k : ℤ)
      (h : ∀ r, effective cap y r - effective cap x r ≤ k) :
      -(k : ℝ) * Real.log scale + Real.log (cappedSite scale cap scaled x) ≤
      Real.log (cappedSite scale cap scaled y) := by
    have site : scale ^ (-k) * cappedSite scale cap scaled x ≤ cappedSite scale cap scaled y := by
      unfold cappedSite recoveredSite
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      rw [mul_left_comm, ← zpow_add₀ sp.ne']
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hs.le ?_) (hn r)
      specialize h r
      omega
    have logs := Real.log_le_log (mul_pos (zpow_pos sp _) (pos x)) site
    rwa [Real.log_mul (zpow_pos sp _).ne' (pos x).ne', Real.log_zpow, Int.cast_neg] at logs
  have low := bound c d M (fun r => (effective_range cap c d m M errors r).2)
  have high := bound d c (-m) (fun r => by
    have := (effective_range cap c d m M errors r).1
    omega)
  rw [Int.cast_neg] at high
  constructor <;> linarith only [low, high]

theorem capped_common_error {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (scaled : Rate → ℝ) (c : Rate → ℤ) (δ : ℤ)
    (hs : 1 < scale) (hn : ∀ r, 0 ≤ scaled r) (hp : 0 < ∑ r, scaled r) :
    Real.log (cappedSite scale cap scaled (fun r => c r + δ)) -
      Real.log (cappedSite scale cap scaled c) = -(δ : ℝ) * Real.log scale := by
  obtain ⟨lower, upper⟩ := capped_log_bounds scale cap scaled c (fun r => c r + δ)
    δ δ hs hn hp (fun r => by omega)
  exact le_antisymm upper lower

end EPARateScalerFocus
