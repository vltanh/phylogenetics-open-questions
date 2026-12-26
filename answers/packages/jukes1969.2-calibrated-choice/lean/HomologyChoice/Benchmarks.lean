module
public import HomologyChoice.Labels
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

theorem errors_per_query (F N : ℝ) (hn : 0 < N) :
    F/N ≤ 1/100 ↔ 100*F ≤ N := by
  rw [div_le_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem classified (F T : ℝ) (ht : 0 < F+T) :
    F/(F+T) ≤ 1/10 ↔ 9*F ≤ T := by
  rw [← fraction_ratio _ _ _ ht, ffrac]
  constructor <;> intro h <;> linarith

theorem pairwise : (184:ℝ)/1000 > 179/1000 ∧ (179:ℝ)/1000 > 175/1000 ∧
    (175:ℝ)/1000 > 148/1000 ∧ (184:ℝ)/1000 - 105/1000 = 79/1000 ∧
    (105:ℝ)/1000 > 40/1000 := by
  norm_num

theorem profile : (488:ℝ)/1000 > 467/1000 ∧ (467:ℝ)/1000 > 442/1000 ∧
    (442:ℝ)/1000 > 340/1000 ∧ (340:ℝ)/1000 > 187/1000 ∧ (187:ℝ)/1000 > 177/1000 ∧
    (177:ℝ)/1000 > 22/1000 ∧ (442:ℝ)/1000 - 187/1000 = 255/1000 := by
  norm_num

theorem architecture : (9236:ℝ)/10000 - 9226/10000 = 10/10000 ∧
    (8999:ℝ)/10000 - 9031/10000 = -32/10000 ∧
    (9100:ℝ)/10000 - 9032/10000 = 68/10000 := by
  norm_num

theorem denominator_reversal :
    (1:ℝ)/100 < 2/100 ∧ (1:ℝ)/(1+1) > 2/(2+20) ∧
    (1:ℝ)/100 ≤ 1/100 ∧ ¬(2:ℝ)/100 ≤ 1/100 ∧
    ¬(1:ℝ)/(1+1) ≤ 1/10 ∧ (2:ℝ)/(2+20) ≤ 1/10 := by
  norm_num

end HomologyChoice
