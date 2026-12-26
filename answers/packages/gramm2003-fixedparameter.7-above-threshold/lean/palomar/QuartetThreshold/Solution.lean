module
public import QuartetThreshold.Model

@[expose] public noncomputable section

namespace QuartetThresholdChallenge
open QuartetThreshold

theorem cap_covers (n k : ℕ) (hn : 4 ≤ n) (hk : k ≤ n) :
    budget n k ≤ cap n := by
  unfold budget cap
  omega

theorem exhaustive_correct (n b : ℕ) (hn : 4 ≤ n) (q : Table n) :
    correct q b (exhaustive q b) := by
  classical
  unfold exhaustive
  cases found : (pool n).powerset.toList.find? (fun t => decide (fits q b t)) with
  | none =>
    change ¬ ∃ t, fits q b t
    rintro ⟨t, ht⟩
    have member : t ∈ (pool n).powerset.toList :=
      Finset.mem_toList.mpr (Finset.mem_powerset.mpr ht.1.1)
    exact (List.find?_eq_none.mp found) t member (decide_eq_true ht)
  | some tree =>
    change fits q b tree
    have test := List.find?_some (p := fun t => decide (fits q b t)) found
    exact of_decide_eq_true test

theorem search_correct (solver : (n : ℕ) → Table n → Option Graph)
    (hWYL : WuYouLin24 solver) (n k : ℕ) (hn : 4 ≤ n) (q : Table n) :
    correct q (budget n k) (solve solver n k q) := by
  classical
  by_cases hk : k ≤ n
  · have belowCap := cap_covers n k hn hk
    have hSearch := hWYL n hn q
    unfold solve
    rw [if_pos hk]
    cases output : solver n q with
    | none =>
      rw [output] at hSearch
      change ¬ ∃ t, fits q (budget n k) t
      rintro ⟨t, ht⟩
      exact hSearch ⟨t, ht.1, ht.2.trans belowCap⟩
    | some t =>
      rw [output] at hSearch
      change correct q (budget n k) (if errors q t ≤ budget n k then some t else none)
      by_cases accept : errors q t ≤ budget n k
      · rw [if_pos accept]
        exact ⟨hSearch.1.1, accept⟩
      · rw [if_neg accept]
        rintro ⟨u, hu⟩
        exact accept ((hSearch.2 u hu.1).trans hu.2)
  · simpa only [solve, if_neg hk] using exhaustive_correct n (budget n k) hn q

theorem fpt_envelope (n k : ℕ) :
    branchEnvelope n k ≤ (1+2^(4*k^2)*(k+1)^5)*(n+1)^20 := by
  unfold branchEnvelope
  split_ifs with hk
  · have hOne : 1 ≤ 1 + 2 ^ (4 * k ^ 2) * (k + 1) ^ 5 := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right ((n+1)^20) hOne
  · have hnk : n ≤ k := by omega
    have hFirst : 2 ^ (4 * n ^ 2) * (n + 1) ^ 5 ≤ 2 ^ (4 * k ^ 2) * (k + 1) ^ 5 := by
      gcongr
    have hSecond : 2 ^ (4 * k ^ 2) * (k + 1) ^ 5 ≤
        (1 + 2 ^ (4 * k ^ 2) * (k + 1) ^ 5) * (n + 1) ^ 20 := by
      have hAdd : 2 ^ (4 * k ^ 2) * (k + 1) ^ 5 ≤
          1 + 2 ^ (4 * k ^ 2) * (k + 1) ^ 5 := by omega
      have hOne : 1 ≤ (n + 1) ^ 20 := Nat.one_le_pow 20 (n+1) (by omega)
      simpa only [mul_one] using Nat.mul_le_mul hAdd hOne
    exact hFirst.trans hSecond

end QuartetThresholdChallenge
