module
public import LCSThreshold.Drift
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical


theorem fixed_sharp (hnull : lcsConstant ≤ (4 / 5 : ℝ)) :
    uniformProbability (fun a : Sample 8192 256 =>
      (4 / 5 : ℝ) + 1 / 250 ≤ optimalScore a) ≤
        Real.exp (-(8589934592 / 255984375 : ℝ)) := by
  have le := (mean_le_constant (n := 8192) (by decide)).trans hnull
  have h := sharp_tail (n := 8192) (m := 256) (by decide) (by decide)
    (fun a => 4/5 + 1/250 ≤ optimalScore a) (1/250) (by norm_num)
    (fun _ hit => (add_le_add_left le (1/250)).trans hit)
  convert h using 2
  norm_num

theorem recorded_tail (hnull : lcsConstant ≤ (4 / 5 : ℝ)) :
    uniformProbability (fun a : Sample 8192 256 =>
      (424835 / 524288 : ℝ) ≤ optimalScore a) ≤
        Real.exp (-(730242529 / 3276600 : ℝ)) := by
  have le := (mean_le_constant (n := 8192) (by decide)).trans hnull
  have h := sharp_tail (n := 8192) (m := 256) (by decide) (by decide)
    (fun a => 424835/524288 ≤ optimalScore a) (27023/2621440) (by norm_num)
    (fun _ hit => le_trans (by linarith only [le]) hit)
  convert h using 2
  norm_num

theorem score_summary (L : ℝ) (capture : L = 1699340) :
    let U := L/(8192*256)
    U = 424835/524288 ∧ U - 1/250 = 52842231/65536000 ∧ 4/5+1/250 < U := by
  subst L
  norm_num

theorem stored_range (offset v : ℝ) (lo : -496486956 ≤ offset)
    (hi : offset ≤ 7844514947) (a : 0 ≤ v) (b : v ≤ 2^24-1) :
    -1 ≤ (offset + 271*v)/2^30 ∧ (offset + 271*v)/2^30 ≤ 12 := by
  constructor <;> linarith

theorem chain_range (u r l : ℝ) (lo : -1 ≤ u) (hi : u ≤ 12)
    (a : 0 ≤ r) (b : r ≤ 1) (c : 0 ≤ l) (d : l ≤ 12) :
    -16 ≤ u+1/2-l*r ∧ u+1/2-l*r ≤ 16 := by
  constructor <;> nlinarith only [lo, hi, d, mul_nonneg c a, mul_le_mul_of_nonneg_left b c]

theorem expand_chain (u v l r : ℝ) :
    2*((u+v)/2 + 1/2 - (l+1)*r + r) =
      (u + 1/2 - l*r) + (v + 1/2 - l*r) := by
  ring

theorem expand_step (u v z R r a b : ℝ)
    (check : u + (1+(a+b)/2)*R ≤ r + (v+z)/2) :
    2*(u+R) ≤ r + (v+r/2-a*R) + (z+r/2-b*R) := by
  linarith

theorem deterministic (rule : ∀ n : ℕ, 24 ≤ n →
    drift n (n-24) (429603489/2^30) 32) :
    (859206978:ℝ)/2^30 ≤ lcsConstant ∧ (4:ℝ)/5 < lcsConstant ∧
      ∀ n : ℕ, n = 2^30 → (80005:ℝ)/100000 < normalizedExpectation n := by
  have a := asymptotic_rate _ _ _ rule
  refine ⟨by linarith only [a],by linarith only [a],?_⟩
  intro n hn
  have h : 24 ≤ n := by rw [hn]; decide
  have est := accumulate _ _ (rule n h)
  rw [Nat.cast_sub h] at est
  push_cast at est
  exact (finite_transfer n hn est).1

end LCSThreshold
