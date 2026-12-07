module

public import ColumnReliability.Thresholds

public section

open scoped BigOperators Classical
open ColumnReliability

namespace ColumnReliabilityChallenge

variable {rows n : ℕ} {length : Fin rows → ℕ}

theorem lifts_partition (selected : Fin n → Slot length)
    (hrows : Function.Injective (fun i => (selected i).1)) (P : Partition n) :
    ∃ A : Alignment length, Projects selected A P := by
  exact ColumnReliability.lifts_partition selected hrows P

theorem coherence_iff_alignment_law (selected : Fin n → Slot length)
    (hrows : Function.Injective (fun i => (selected i).1)) (p : Edge n → ℝ) :
    Coherent p ↔ ∃ q : Law (Alignment length), alignmentMarginals selected q = p := by
  exact ColumnReliability.coherence_iff_alignment_law selected hrows p

theorem pair_count_expectation {n : ℕ} (p : Edge n → ℝ)
    (q : Law (Partition n)) (h : Compatible p q) :
    expectation q (fun P => count P) = ∑ e, p e := by
  exact ColumnReliability.pair_count_expectation p q h

theorem sharp_attained_range {n : ℕ} (p : Edge n → ℝ) (h : Coherent p) (f : Partition n → ℝ) :
    ∃ qlo qhi : Law (Partition n), Compatible p qlo ∧ Compatible p qhi ∧
      EventRange p f (expectation qlo f) (expectation qhi f) := by
  exact ColumnReliability.sharp_attained_range p h f

theorem partition_separation_by_cuts {n : ℕ} (P : Partition n) (e : Edge n) :
    1 - (pairMatch P e : ℝ) = (1 / 2 : ℝ) * ∑ i ∈ blockLabels P, separates (block P i) e := by
  exact ColumnReliability.partition_separation_by_cuts P e

theorem attainable_uniform_law (hn : 2 ≤ n) {x : ℕ} (hx : Attainable n x) :
    ∃ q : Law (Partition n), Compatible (fun _ : Edge n => (x : ℝ) / pairTotal n) q ∧
      ∀ t, expectation q (threshold t) = (if t ≤ (x : ℤ) then 1 else 0) := by
  exact ColumnReliability.attainable_uniform_law hn hx

theorem equal_marginal_threshold {n a b : ℕ} {t : ℤ} (hn : 2 ≤ n)
    (ht : 1 ≤ t ∧ t ≤ (pairTotal n : ℤ)) (hcounts : AdjacentCounts n t a b)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    EventRange (fun _ : Edge n => p) (threshold t)
      (max 0 (((pairTotal n : ℝ) * p - a) / ((pairTotal n : ℝ) - a)))
      (min 1 ((pairTotal n : ℝ) * p / b)) := by
  exact ColumnReliability.equal_marginal_threshold hn ht hcounts p hp

end ColumnReliabilityChallenge
