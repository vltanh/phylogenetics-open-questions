module

public import FastTree.Obstruction

@[expose] public section

namespace FastTree

open Finset
open scoped BigOperators

theorem sum_indices (n : ℕ) : (∑ i ∈ range n, i) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ]
      simp [Nat.choose_one_right, add_comm]

theorem sum_choose_two (n : ℕ) : (∑ i ∈ range n, i.choose 2) = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ]
      exact Nat.add_comm _ _

/-- Count actual distinct bulk requests using their unique order k<i<j. -/
theorem count_bulk (n : ℕ) :
    (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      if k < i ∧ i < j then 1 else 0) = bulkCount n := by
  have inner (i j : Fin n) :
      (∑ k : Fin n, if k < i ∧ i < j then 1 else 0) =
        if i < j then i.val else 0 := by
    by_cases h : i < j
    · simpa [h] using sum_initial_nat n i.val (Nat.le_of_lt i.isLt)
    · simp [h]
  simp_rw [inner]
  have middle (j : Fin n) :
      (∑ i : Fin n, if i < j then i.val else 0) = j.val.choose 2 := by
    change (∑ i : Fin n, if i.val < j.val then i.val else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val then i else 0),
      sum_range_cut (fun i => i) n j.val
      (Nat.le_of_lt j.isLt), sum_indices]
  simp_rw [middle]
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2), sum_choose_two]
  rfl

theorem count_boosters (n : ℕ) :
    (∑ i : Fin n, ∑ d : Fin (2*n), if d.val < 2*n-i.val then 1 else 0) =
      boosterCount n := by
  simp_rw [sum_initial_nat (2*n) _ (Nat.sub_le _ _)]
  exact Fin.sum_univ_eq_sum_range (fun i => 2*n-i) n

theorem family_score_upper {n : ℕ} (H : Hierarchy (Taxon n)) :
    familyScore H ≤ inputCount n := by
  classical
  unfold familyScore inputCount
  apply Nat.add_le_add
  · rw [← count_bulk n]
    unfold bulkScore
    apply sum_le_sum; intro j _
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro k _
    split_ifs <;> simp_all
  · rw [← count_boosters n]
    unfold boosterScore
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro d _
    split_ifs <;> simp_all

theorem good_score (n : ℕ) : familyScore (goodTree n) = inputCount n := by
  classical
  unfold familyScore inputCount
  congr 1
  · rw [← count_bulk n]
    unfold bulkScore
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro k _
    by_cases h : k < i ∧ i < j
    · simp [h.1, h.2, good_bulk k i j h.1 h.2]
    · have hn : ¬(k < i ∧ i < j ∧ Displays (goodTree n) (main i) (main j) (main k)) :=
        fun h' => h ⟨h'.1, h'.2.1⟩
      simp [h, hn]
  · rw [← count_boosters n]
    unfold boosterScore
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro d _
    simp [good_booster i d]

theorem fasttree_score {n : ℕ} (r : Ranking (Taxon n))
    (hs : Sorted (closeness (input n)) r) : familyScore (output r) = boosterCount n := by
  classical
  have bulk : bulkScore (output r) = 0 := by
    unfold bulkScore
    apply sum_eq_zero; intro j _
    apply sum_eq_zero; intro i _
    apply sum_eq_zero; intro k _
    by_cases h : k < i ∧ i < j
    · simp [h.1, h.2, bulk_rejected hs k i j h.1 h.2]
    · have hn : ¬(k < i ∧ i < j ∧ Displays (output r) (main i) (main j) (main k)) :=
        fun h' => h ⟨h'.1, h'.2.1⟩
      simp [hn]
  have boost : boosterScore (output r) = boosterCount n := by
    rw [← count_boosters n]
    unfold boosterScore
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro d _
    simp [booster_displayed hs i d]
  simp [familyScore, bulk, boost]

theorem sum_indices_int (n : ℕ) :
    2*(∑ i ∈ range n, (i : ℤ)) = (n : ℤ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ]
      push_cast
      nlinarith [ih]

theorem booster_twice (n : ℕ) : 2*boosterCount n = n*(3*n+1) := by
  have hb : (boosterCount n : ℤ) = 2*(n : ℤ)*n - ∑ i ∈ range n, (i : ℤ) := by
    unfold boosterCount
    rw [Nat.cast_sum]
    have hcast : (∑ i ∈ range n, ((2*n-i : ℕ) : ℤ)) =
        ∑ i ∈ range n, (2*(n : ℤ)-i) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.cast_sub (by have := mem_range.mp hi; omega)]
      push_cast; ring
    rw [hcast, sum_sub_distrib]
    simp; ring
  have h : 2*(boosterCount n : ℤ) = (n : ℤ)*(3*n+1) := by
    rw [hb]
    nlinarith [sum_indices_int n]
  exact_mod_cast h

theorem choose_two_int (n : ℕ) : 2*(n.choose 2 : ℤ) = (n : ℤ)*(n-1) := by
  rw [← sum_indices]
  push_cast
  exact sum_indices_int n

theorem bulk_six_int (n : ℕ) :
    6*(bulkCount n : ℤ) = (n : ℤ)*(n-1)*(n-2) := by
  unfold bulkCount
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      nlinarith [choose_two_int n]

theorem bulk_six (n : ℕ) (hn : 2 ≤ n) :
    6*bulkCount n = n*(n-1)*(n-2) := by
  have hcast : ((6 * bulkCount n : ℕ) : ℤ) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hn, Nat.cast_ofNat]
    exact bulk_six_int n
  exact_mod_cast hcast

theorem retained_fraction (n : ℕ) (hn : 0 < n) :
    (boosterCount n : ℚ) / inputCount n =
      3*(3*(n : ℚ)+1)/((n : ℚ)^2+6*n+5) := by
  have hb : 2*(boosterCount n : ℚ) = (n : ℚ)*(3*n+1) := by
    exact_mod_cast booster_twice n
  have hq : 6*(bulkCount n : ℚ) = (n : ℚ)*(n-1)*(n-2) := by
    exact_mod_cast bulk_six_int n
  have bn : (boosterCount n : ℚ) = (n : ℚ)*(3*n+1)/2 := by linarith
  have tn : (inputCount n : ℚ) = (n : ℚ)*((n : ℚ)^2+6*n+5)/6 := by
    simp only [inputCount, Nat.cast_add]
    nlinarith
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hd : (0 : ℚ) < (n : ℚ)^2+6*n+5 := by positivity
  rw [bn, tn]
  field_simp [ne_of_gt hp, ne_of_gt hd]
  ring

/-- Every proposed integer approximation factor fails on a compatible member.
The larger inequality is deliberate: OPT is strictly more than (k+1) times ALG. -/
theorem no_constant_factor (k : ℕ) :
    ∃ n ≥ 3, (k+1)*boosterCount n < inputCount n := by
  let n := 12*k+15
  refine ⟨n, by omega, ?_⟩
  have hb := booster_twice n
  have hq := bulk_six n (by omega)
  have hs := congrArg (fun z : ℕ => (k+1)*z) hb
  have hn₁ : n-1 = 12*k+14 := by omega
  have hn₂ : n-2 = 12*k+13 := by omega
  rw [hn₁, hn₂] at hq
  dsimp only [n] at hb hq hs
  unfold inputCount
  nlinarith [Nat.zero_le (k*k*k), Nat.zero_le (k*k)]

end FastTree
