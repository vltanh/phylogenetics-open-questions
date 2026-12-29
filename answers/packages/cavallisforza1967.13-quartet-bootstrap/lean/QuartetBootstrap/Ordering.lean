module
public import QuartetBootstrap.Bounds
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

namespace Datum

variable {a : Datum} {b : Bool}

theorem scale_pos : 0 < scale := by norm_num [scale]

theorem gap_fit {m n : ℕ} {x y : ℝ} (l : Fits m x 2) (r : Fits n y 2) :
    |scale * |x-y| - Nat.dist m n| ≤ 2 := by
  have sub : (Nat.dist m n : ℝ) = |(m : ℝ)-n| := by
    rcases le_total m n with le|ge
    · simp [Nat.dist,Nat.sub_eq_zero_of_le le,Nat.cast_sub le,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr le))]
    · simp [Nat.dist,Nat.sub_eq_zero_of_le ge,Nat.cast_sub ge,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ge))]
  rw [sub,← abs_of_pos scale_pos,← abs_mul]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  unfold Fits at l r
  rw [abs_le]
  constructor <;> linarith

theorem minimum (f : Split → ℝ) (s : Split)
    (best : ∀ t, t ≠ s → f s < f t) :
    selectMin f = s ∧ ¬ (f 0 = f 1 ∧ f 1 = f 2) := by
  fin_cases s
  · have l : f 0 < f 1 := best 1 (by decide)
    have r : f 0 < f 2 := best 2 (by decide)
    exact ⟨by simp [selectMin,l.le,r.le],fun h => l.ne h.1⟩
  · have l : f 1 < f 0 := best 0 (by decide)
    have r : f 1 < f 2 := best 2 (by decide)
    exact ⟨by simp [selectMin,l.not_ge,r.le],fun h => r.ne h.2⟩
  · have l : f 2 < f 0 := best 0 (by decide)
    have r : f 2 < f 1 := best 1 (by decide)
    exact ⟨by simp [selectMin,l.not_ge,r.not_ge],fun h => r.ne h.2.symm⟩

theorem pick_raw (h : Accurate a b)
    (test : ∀ t, t = a.raw ∨ a.gap a.raw + 4 < a.gap t) :
    rawBest (resampled b a.count) = a.raw := by
  let f := opposite (resampled b a.count)
  let g : Split → ℝ := ![|f 1 - f 2|,|f 0 - f 2|,|f 0 - f 1|]
  have ok (i : Split) : |scale * g i - a.gap i| ≤ 2 := by
    fin_cases i
    · exact gap_fit (sums h 1) (sums h 2)
    · exact gap_fit (sums h 0) (sums h 2)
    · exact gap_fit (sums h 0) (sums h 1)
  refine (minimum g a.raw ?_).1
  intro t ne
  have min : (a.gap a.raw : ℝ) + 4 < a.gap t := by exact_mod_cast (test t).resolve_left ne
  apply (mul_lt_mul_iff_right₀ scale_pos).mp
  linarith [(abs_le.mp (ok t)).1,(abs_le.mp (ok a.raw)).2]

theorem pick_strict (h : Accurate a b)
    (test : ∀ t, t = a.split ∨ a.opp a.split + 2 < a.opp t) :
    selectMin (opposite (resampled b a.count)) = a.split ∧
    chosen (resampled b a.count) = some a.split := by
  let f := opposite (resampled b a.count)
  have best (t) (ne : t ≠ a.split) : f a.split < f t := by
    have min : (a.opp a.split : ℝ) + 2 < a.opp t := by exact_mod_cast (test t).resolve_left ne
    apply (mul_lt_mul_iff_right₀ scale_pos).mp
    exact ((sums h _).2.trans_lt min).trans_le (sums h t).1
  obtain ⟨s,ne⟩ := minimum f _ best
  exact ⟨s,(ite_eq_right ne).trans (congrArg some s)⟩

end Datum
end QuartetBootstrap
