module

public import StarMoments.RadialDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

private theorem parity_pivot {s w : ℕ → ℝ} {i k : ℕ} (hi : i ≤ k)
    (hs : oddBalance s k) (hw : oddBalance w k)
    (h : ∀ j ≤ k, j ≠ i → w j = w 0 * s j) :
    w i = w 0 * s i := by
  have ha : (∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * (k.choose j : ℝ) * (w j - w 0*s j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, show (∑ j ∈ Finset.range (k+1),
      (-1:ℝ)^j * (k.choose j : ℝ) * w j) = 0 from hw]
    have ht := congrArg (fun y => w 0 * y) (show _ = (0:ℝ) from hs)
    rw [Finset.mul_sum,mul_zero] at ht
    apply sub_eq_zero.mpr
    apply Eq.trans ht.symm
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))] at ha
  · have hp : (k.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp))
  intro j hj hji
  rw [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hji,sub_self,mul_zero]

/-- `lem:averages` Through an odd cutoff, the prescribed zeros and the odd equations determine all means from the initial one. -/
theorem forced_shells {s w : ℕ → ℝ} (hs : oscillating s) {K : ℕ} (hk : ¬ Even K)
    (hw : ∀ k ≤ K, ¬ Even k → oddBalance w k)
    (hz : ∀ j ≤ K, s j = 0 → w j = 0) :
    ∀ i ≤ K, w i = w 0 * s i := by
  obtain ⟨h0,_,he,ho,_,_,hb⟩ := hs
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h0' : i = 0
    · simp [h0',h0]
    by_cases hi' : Even i
    · rw [Nat.even_iff] at hi' hk
      by_cases ha : i % 4 = 0
      · have hh : s i = 0 := by
          convert he (i/4-1) using 2
          omega
        rw [hz i hi hh,hh,mul_zero]
      have ht : i+1 ≤ K := by omega
      have hh : s (i+1) = 0 := by
        convert ho (i/4) using 2
        omega
      have hodd : ¬ Even (i+1) := by rw [Nat.even_iff]; omega
      apply parity_pivot (Nat.le_succ i) (hb _ hodd) (hw _ ht hodd)
      intro j hj hji
      by_cases hl : j < i
      · exact ih j hl (by omega)
      rw [show j = i+1 by omega,hz (i+1) ht hh,hh,mul_zero]
    apply parity_pivot (le_refl i) (hb _ hi') (hw i hi hi')
    intro j hj hji
    exact ih j (by omega) (hj.trans hi)
end StarMoments
