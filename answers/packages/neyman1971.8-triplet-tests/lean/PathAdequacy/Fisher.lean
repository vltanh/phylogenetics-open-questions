module
public import PathAdequacy.Rows
public import PathAdequacy.Ratio
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem fisher_bound (K D U : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : 2*b*(1-a) ≤ 3*a*(1-b)) :
    boundedRatio (fisherLaw K D U a b) (fisherRef K D U) (U-D) (min K U) ∧
      ∀ y ∈ Icc (U-D) (min K U), 0 < fisherRef K D U y := by
  constructor
  · intro y lower upper
    have e : K-y = K-(y+1)+1 := by omega
    have f : U-y = U-(y+1)+1 := by omega
    have g : D-(U-(y+1)) = D-(U-y)+1 := by omega
    have h1 : 0 ≤ 1-a := sub_nonneg.mpr ha'
    have h2 : 0 ≤ 1-b := sub_nonneg.mpr hb'
    have n1 : 0 ≤ fisherCoeff K D U y := by unfold fisherCoeff; positivity
    have n2 : 0 ≤ fisherCoeff K D U (y+1) := by unfold fisherCoeff; positivity
    have p := mul_le_mul_of_nonneg_left h (show 0 ≤
      fisherCoeff K D U y * fisherCoeff K D U (y+1) * b^y * (1-b)^(K-(y+1)) *
      a^(U-(y+1)) * (1-a)^(D-(U-y)) * 3^y * 2^(K-(y+1)) by positivity)
    unfold fisherLaw fisherRef
    rw [g, pow_succ (1-a), e, pow_succ (1-b), pow_succ (2:ℝ), f, pow_succ a, pow_succ b,
      pow_succ (3:ℝ)]
    rw [f] at p
    convert p using 1 <;> ring
  intro y hy
  rw [mem_Icc] at hy
  have p : 0 < K.choose y := Nat.choose_pos (by omega)
  have q : 0 < D.choose (U-y) := Nat.choose_pos (by omega)
  unfold fisherRef fisherCoeff
  positivity

theorem bino_bound (N : ℕ) (p r : ℝ) (lo : 0 ≤ p) (le : p ≤ r) (hi : r < 1)
    (pos : 0 < r) :
    boundedRatio (bino N p) (bino N r) 0 N ∧
      ∀ i ∈ Icc 0 N, 0 < bino N r i := by
  have rp := sub_pos.mpr hi
  have pp := sub_pos.mpr (le.trans_lt hi)
  constructor
  · intro i _ h
    have fact : p*(1-r) ≤ r*(1-p) := by linarith
    have z := mul_le_mul_of_nonneg_left fact (show 0 ≤
      (N.choose i : ℝ) * N.choose (i+1) * p^i * (1-p)^(N-(i+1)) * r^i * (1-r)^(N-(i+1))
      by positivity)
    unfold bino
    rw [show N-i = N-(i+1)+1 by omega,pow_succ (1-p),pow_succ (1-r),pow_succ p,pow_succ r]
    convert z using 1 <;> ring
  intro i h
  have q := Nat.choose_pos (mem_Icc.mp h).2
  unfold bino
  positivity

end PathAdequacy
