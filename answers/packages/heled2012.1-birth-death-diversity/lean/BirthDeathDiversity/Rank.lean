module

public import BirthDeathDiversity.RankDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open scoped BigOperators

theorem mergerChoices_card (k : ℕ) :
    (mergerChoices k).card = k * (k - 1) := by
  simp [mergerChoices, Finset.offDiag_card, Nat.mul_sub_left_distrib]

theorem taggedMergerChoices_card {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    (taggedMergerChoices a b).card = 2 := by
  apply Finset.card_pair
  exact fun h => hab (congrArg Prod.fst h)

theorem taggedMergerChoices_subset {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    taggedMergerChoices a b ⊆ mergerChoices k := by
  intro p hp
  simp only [taggedMergerChoices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · simpa [mergerChoices] using hab
  · simpa [mergerChoices] using hab.symm

theorem uniformTaggedHazard_eq {k : ℕ} (hk : 2 ≤ k)
    {a b : Fin k} (hab : a ≠ b) :
    uniformTaggedHazard a b = pairHazard k := by
  unfold uniformTaggedHazard pairHazard
  rw [taggedMergerChoices_card hab, mergerChoices_card]
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
  rfl

theorem pairHazard_pos {k : ℕ} (hk : 2 ≤ k) : 0 < pairHazard k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hkpred : 0 < (k : ℝ) - 1 := by linarith
  unfold pairHazard
  positivity

theorem pairHazard_le_one {k : ℕ} (hk : 2 ≤ k) : pairHazard k ≤ 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hkpred : 0 < (k : ℝ) - 1 := by linarith
  have hden : 0 < (k : ℝ) * ((k : ℝ) - 1) := mul_pos hkpos hkpred
  rw [pairHazard, div_le_one hden]
  nlinarith

theorem pairSurvival_formula {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    pairSurvival n k =
      ((k : ℝ) - 1) * ((n : ℝ) + 1) /
        (((n : ℝ) - 1) * ((k : ℝ) + 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hkp1 : (k : ℝ) + 1 ≠ 0 := by linarith
  induction n, hkn using Nat.le_induction with
  | base =>
      simp only [pairSurvival, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k),
        Finset.prod_empty]
      field_simp
  | succ n hkn ih =>
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans hk hkn)
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
      rw [pairSurvival, Finset.prod_Icc_succ_top (by omega : k + 1 ≤ n + 1)]
      change pairSurvival n k * (1 - pairHazard (n + 1)) = _
      rw [ih, pairHazard]
      push_cast
      simp only [add_sub_cancel_right]
      field_simp [hn0, hn1, hnp1, hk1, hkp1]
      <;> ring

theorem pairRankMass_eq_weight {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    pairRankMass n k = pairRankWeight n k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans hk hkn)
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hkp1 : (k : ℝ) + 1 ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [pairRankMass, pairSurvival_formula hk hkn, pairHazard, pairRankWeight]
  field_simp
  <;> ring

theorem pairRankWeight_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    0 < pairRankWeight n k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnpred : 0 < (n : ℝ) - 1 := by linarith
  have hkpos : 0 < (k : ℝ) := by linarith
  unfold pairRankWeight
  positivity

theorem pairRankWeight_nonneg {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    0 ≤ pairRankWeight n k := le_of_lt (pairRankWeight_pos hn hk)

theorem pairRankWeight_partial_fraction {n k : ℕ} (hk : 2 ≤ k) :
    pairRankWeight n k =
      (2 * ((n : ℝ) + 1) / ((n : ℝ) - 1)) *
        (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hkp1 : (k : ℝ) + 1 ≠ 0 := by linarith
  unfold pairRankWeight
  by_cases hn : (n : ℝ) - 1 = 0
  · simp [hn]
  · field_simp
    <;> ring

theorem reciprocal_rank_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 2 n, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) =
      1 / 2 - 1 / ((n : ℝ) + 1) := by
  have h := Finset.sum_Icc_sub hn (fun k : ℕ => 1 / (k : ℝ))
  have hneg := congrArg Neg.neg h
  push_cast at hneg
  rw [← Finset.sum_neg_distrib] at hneg
  convert hneg using 1 <;> simp

theorem pairRankWeight_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 2 n, pairRankWeight n k) = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
  calc
    (∑ k ∈ Finset.Icc 2 n, pairRankWeight n k) =
        ∑ k ∈ Finset.Icc 2 n,
          (2 * ((n : ℝ) + 1) / ((n : ℝ) - 1)) *
            (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact pairRankWeight_partial_fraction (Finset.mem_Icc.mp hk).1
    _ = (2 * ((n : ℝ) + 1) / ((n : ℝ) - 1)) *
        (1 / 2 - 1 / ((n : ℝ) + 1)) := by
      rw [← Finset.mul_sum, reciprocal_rank_sum hn]
    _ = 1 := by field_simp <;> ring

theorem pairRankMass_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 2 n, pairRankMass n k) = 1 := by
  calc
    (∑ k ∈ Finset.Icc 2 n, pairRankMass n k) =
        ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact pairRankMass_eq_weight (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    _ = 1 := pairRankWeight_sum hn

end BirthDeathDiversity
