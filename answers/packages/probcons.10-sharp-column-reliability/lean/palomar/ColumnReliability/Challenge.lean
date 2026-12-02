import ColumnReliability.Defs

open scoped BigOperators
open ColumnReliability

namespace ColumnReliabilityChallenge

theorem lifts_partition {rows n : ℕ} {length : Fin rows → ℕ}
    (selected : Fin n → Slot length)
    (hrows : Function.Injective (fun i => (selected i).1)) (P : Partition n) :
    ∃ A : Alignment length, Projects selected A P := by
  sorry

theorem coherence_iff_alignment_law {rows n : ℕ} {length : Fin rows → ℕ}
    (selected : Fin n → Slot length)
    (hrows : Function.Injective (fun i => (selected i).1)) (p : Edge n → ℝ) :
    Coherent p ↔ ∃ q : Law (Alignment length), alignmentMarginals selected q = p := by
  sorry

theorem sharp_lp_range {n : ℕ} (p : Edge n → ℝ) (h : Coherent p) (f : Partition n → ℝ) :
    ∃ qlo qhi : Law (Partition n),
      Compatible p qlo ∧ Compatible p qhi ∧
      supportSize qlo ≤ pairTotal n + 1 ∧ supportSize qhi ≤ pairTotal n + 1 ∧
      EventRange p f (expectation qlo f) (expectation qhi f) := by
  sorry

theorem pair_count_expectation {n : ℕ} (p : Edge n → ℝ)
    (q : Law (Partition n)) (h : Compatible p q) :
    expectation q (fun P => count P) = ∑ e, p e := by
  sorry

theorem partition_separation_by_cuts {n : ℕ} (P : Partition n) (e : Edge n) :
    1 - (pairMatch P e : ℝ) = (1 / 2 : ℝ) * ∑ i ∈ blockLabels P, separates (block P i) e := by
  sorry

theorem lower_all_correct_cut {n : ℕ} (hn : 2 ≤ n) (p : Edge n → ℝ) (h : Coherent p) :
    ∃ x : CutLaw n, CutFeasible p x ∧
      (∀ x', CutFeasible p x' → cutMass x' ≤ cutMass x) ∧
      ∃ qlo : Law (Partition n), Compatible p qlo ∧
        expectation qlo allCorrect = max 0 (1 - cutMass x) ∧
        ∀ q, Compatible p q → expectation qlo allCorrect ≤ expectation q allCorrect := by
  sorry

theorem attainable_recurrence (n x : ℕ) (hn : 0 < n) :
    Attainable n x ↔
      ∃ b y : ℕ, 1 ≤ b ∧ b ≤ n ∧ Attainable (n - b) y ∧ x = y + b.choose 2 := by
  sorry

theorem equal_marginal_threshold {n a b : ℕ} {t : ℤ} (hn : 2 ≤ n)
    (ht : 1 ≤ t ∧ t ≤ (pairTotal n : ℤ)) (hcounts : AdjacentCounts n t a b)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    EventRange (fun _ : Edge n => p) (threshold t)
      (max 0 (((pairTotal n : ℝ) * p - a) / ((pairTotal n : ℝ) - a)))
      (min 1 ((pairTotal n : ℝ) * p / b)) := by
  sorry

theorem equal_marginal_all_correct {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    EventRange (fun _ : Edge n => p) allCorrect
      (max 0 (1 - (n : ℝ) * (1 - p) / 2)) p := by
  sorry

end ColumnReliabilityChallenge
