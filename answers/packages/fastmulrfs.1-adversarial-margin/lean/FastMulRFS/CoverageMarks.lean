module
public import FastMulRFS.CoverageDefs

@[expose] public section
namespace FastMulRFS.Counterexample
open Finset

private lemma onto_nonneg (k : ℕ) :
    0 ≤ ontoMarks 1 k ∧ 0 ≤ ontoMarks 2 k ∧
      0 ≤ ontoMarks 3 k ∧ 0 ≤ ontoMarks 4 k := by
  induction k with
  | zero => norm_num [ontoMarks]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num [ontoMarks]
    simp [ontoMarks, hk, pow_succ] at ih ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma onto_small (k : ℕ) :
    ontoMarks 3 k + 2 * ontoMarks 2 k + ontoMarks 1 k ≤ 3^k := by
  by_cases hk : k = 0
  · simp [ontoMarks, hk]
  have h : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  simp [ontoMarks, hk]
  linarith

private lemma onto_large (k : ℕ) (hk : 9 ≤ k) : (3:ℚ)^(k+2) ≤ ontoMarks 4 k := by
  have h : (13:ℚ)*3^k ≤ 4^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [pow_succ, pow_succ]
      linarith [show (0:ℚ) ≤ 4^k by positivity]
  have h' : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  simp [ontoMarks, show k ≠ 0 by omega, pow_add]
  linarith

private lemma pair_nonneg (m n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 6) :
    0 ≤ markedClade m n 2 := by
  refine sum_nonneg fun k _ => div_nonneg (mul_nonneg (onto_nonneg k).2.1 ?_) (by positivity)
  interval_cases n
  · exact (onto_nonneg _).2.1
  · exact (onto_nonneg _).2.2.1
  · exact (onto_nonneg _).2.2.2

private lemma triple_bound (m : ℕ) :
    markedClade m 6 3 + 2 * markedClade m 5 3 + markedClade m 4 3 ≤ 3^m / 3 := by
  let a (k : ℕ) : ℚ := 3^m / (max 3 k : ℕ)
  unfold markedClade
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ k ∈ range m, (a k - a (k+1)) := by
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp hk
      by_cases h : 3 ≤ k
      · have h3 : ontoMarks 3 k ≤ 3^k := by
          have ht := onto_nonneg k
          linarith [onto_small k]
        have hs : 0 ≤ ontoMarks 3 (m-k) + 2*ontoMarks 2 (m-k) + ontoMarks 1 (m-k) := by
          have ht := onto_nonneg (m-k)
          linarith
        have ht := mul_le_mul h3 (onto_small (m-k)) hs (by positivity)
        rw [← pow_add, Nat.add_sub_of_le hk'.le] at ht
        have kp : (0:ℚ) < k := by exact_mod_cast (by omega : 0 < k)
        calc
          _ = ontoMarks 3 k * (ontoMarks 3 (m-k) + 2*ontoMarks 2 (m-k) +
              ontoMarks 1 (m-k)) / (k*((k:ℚ)+1)) := by norm_num; ring
          _ ≤ 3^m / (k*((k:ℚ)+1)) := div_le_div_of_nonneg_right ht (by positivity)
          _ = _ := by
            unfold a
            rw [max_eq_right h, max_eq_right (by omega : 3 ≤ k+1), Nat.cast_add, Nat.cast_one]
            field_simp
            ring
      · have hz : ontoMarks 3 k = 0 := by
          have hk2 : k ≤ 2 := by omega
          interval_cases k <;> norm_num [ontoMarks]
        unfold a
        rw [max_eq_left (by omega : k ≤ 3), max_eq_left (by omega : k+1 ≤ 3)]
        simp [hz]
    _ = a 0 - a m := sum_range_sub' _ _
    _ ≤ _ := by
      have hn : 0 ≤ a m := by unfold a; positivity
      simpa [a] using (sub_le_self (a 0) hn)

private lemma pair_bound (m : ℕ) (hm : 11 ≤ m) : 3^m / 3 ≤ markedClade m 6 2 := by
  have h := onto_large (m-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at h
  unfold markedClade
  apply le_trans _ (single_le_sum (f := fun k => ontoMarks 2 k * ontoMarks (6-2) (m-k) /
      (k * ((k:ℚ)+1))) (fun k _ =>
        div_nonneg (mul_nonneg (onto_nonneg k).2.1 (onto_nonneg (m-k)).2.2.2) (by positivity))
      (mem_range.mpr (by omega : 2 < m)))
  rw [show ontoMarks 2 2 = 2 by norm_num [ontoMarks]]
  norm_num
  linarith

set_option maxHeartbeats 1200000 in
private lemma short_check (m : ℕ) (hm : m ≤ 7) :
    (if m = 6 then 5 else 0 : ℚ) ≤ markedClade m 6 2 - markedClade m 6 3 ∧
    markedClade m 5 3 ≤ markedClade m 5 2 ∧ markedClade m 4 3 ≤ markedClade m 4 2 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private lemma middle_check (m : ℕ) (hm : 8 ≤ m) (hm' : m ≤ 10) :
    markedClade m 6 3 + 2 * markedClade m 5 3 + markedClade m 4 3 ≤ markedClade m 6 2 := by
  interval_cases m <;> decide +kernel

/-- Complete coverage supplies a positive contribution at m=6. Any
subset of the incomplete species classes can be retained. `lem:marks` -/
theorem marked_clade_margin (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 2) :
    (if m = 6 then 5 else 0 : ℝ) ≤
    ((markedClade m 6 2 : ℝ) - markedClade m 6 3) +
    a * ((markedClade m 4 2 : ℝ) - markedClade m 4 3) +
    b * ((markedClade m 5 2 : ℝ) - markedClade m 5 3) := by
  by_cases hm : m ≤ 7
  · obtain ⟨h,h5,h4⟩ := short_check m hm
    have hc : (if m = 6 then 5 else 0 : ℝ) ≤
        (markedClade m 6 2 : ℝ) - markedClade m 6 3 := by exact_mod_cast h
    exact (le_add_of_nonneg_right
      (mul_nonneg ha (sub_nonneg.mpr (by exact_mod_cast h4)))).trans' hc |>.trans
        (le_add_of_nonneg_right (mul_nonneg hb (sub_nonneg.mpr (by exact_mod_cast h5))))
  rw [ite_eq_right (by omega : m ≠ 6)]
  have h : markedClade m 6 3 + 2 * markedClade m 5 3 + markedClade m 4 3 ≤ markedClade m 6 2 :=
    if h' : m ≤ 10 then middle_check m (by omega) h'
      else (triple_bound m).trans (pair_bound m (by omega))
  have h3 (n : ℕ) (hn : n = 4 ∨ n = 5) : 0 ≤ markedClade m n 3 := by
    refine sum_nonneg fun k _ =>
      div_nonneg (mul_nonneg (onto_nonneg k).2.2.1 ?_) (by positivity)
    rcases hn with rfl|rfl
    · exact (onto_nonneg _).1
    · exact (onto_nonneg _).2.1
  have h' : (markedClade m 6 3 : ℝ) + 2 * markedClade m 5 3 +
      markedClade m 4 3 ≤ markedClade m 6 2 := by exact_mod_cast h
  have h4 : 0 ≤ (markedClade m 4 2 : ℝ) := by exact_mod_cast pair_nonneg m 4 le_rfl (by decide)
  have h5 : 0 ≤ (markedClade m 5 2 : ℝ) := by exact_mod_cast pair_nonneg m 5 (by decide) (by decide)
  have ht4 : 0 ≤ (markedClade m 4 3 : ℝ) := by exact_mod_cast h3 4 (.inl rfl)
  have ht5 : 0 ≤ (markedClade m 5 3 : ℝ) := by exact_mod_cast h3 5 (.inr rfl)
  linarith only [h', mul_nonneg ha h4, mul_nonneg hb h5,
    mul_le_mul_of_nonneg_right ha' ht4, mul_le_mul_of_nonneg_right hb' ht5]

end FastMulRFS.Counterexample
