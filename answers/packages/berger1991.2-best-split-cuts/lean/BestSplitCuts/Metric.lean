import BestSplitCuts.Reduction

namespace BestSplitCuts
open scoped BigOperators

/-- A variable residue alphabet with off-diagonal distances two or three. -/
def graphMetric {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a b : V) : ℚ :=
  if a = b then 0 else 2 + if adj a b then 1 else 0

theorem graphMetric_self {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a : V) :
    graphMetric adj a a = 0 := by simp [graphMetric]

theorem graphMetric_positive {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) {a b : V} (h : a ≠ b) : 0 < graphMetric adj a b := by
  cases ha : adj a b <;> norm_num [graphMetric, h, ha]

theorem graphMetric_symmetric {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (hs : ∀ a b, adj a b = adj b a) (a b : V) :
    graphMetric adj a b = graphMetric adj b a := by
  by_cases h : a = b
  · subst b
    simp [graphMetric]
  · simp [graphMetric, h, Ne.symm h, hs a b]

theorem graphMetric_triangle {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (a b c : V) :
    graphMetric adj a c ≤ graphMetric adj a b + graphMetric adj b c := by
  by_cases hab : a = b
  · subst b; simp [graphMetric]
  by_cases hbc : b = c
  · subst c; simp [graphMetric]
  by_cases hac : a = c
  · subst c
    cases h₁ : adj a b <;> cases h₂ : adj b a <;>
      norm_num [graphMetric, hab, Ne.symm hab, h₁, h₂]
  · cases h₁ : adj a b <;> cases h₂ : adj b c <;> cases h₃ : adj a c <;>
      norm_num [graphMetric, hab, hbc, hac, h₁, h₂, h₃]

/-- Unweighted SP over all unordered pairs: the full square indexing gives zero
weight to the diagonal and lower triangle solely to count each pair once. -/
def metricModel (n : ℕ) (adj : Fin n → Fin n → Bool) :
    PairModel (Fin n) (Fin n × Fin n) :=
  ⟨Prod.fst, Prod.snd, fun p => if p.1 < p.2 then 1 else 0,
    fun p => graphMetric adj p.1 p.2, 1⟩

def graphCut (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) : ℚ :=
  ∑ p : Fin n × Fin n,
    if p.1 < p.2 then (if adj p.1 p.2 then cutBit (x p.1) (x p.2) else 0) else 0

/-- Every simple graph is encoded by an unweighted one-column SP instance with
a residue metric in {0,2,3}, positive gap cost one, and one residue per vertex. -/
theorem metric_gain (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) :
    cutGain (metricModel n adj) x = graphCut n adj x := by
  unfold cutGain graphCut
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 < p.2
  · have hn : p.1 ≠ p.2 := ne_of_lt h
    cases ha : adj p.1 p.2 <;> simp [metricModel, graphMetric, h, hn, ha]
  · simp [metricModel, h]

theorem metric_threshold (n : ℕ) (adj : Fin n → Fin n → Bool)
    (k : ℚ) (hk : 0 < k) :
    (∃ x : Fin n → Bool, k ≤ graphCut n adj x) ↔
    (∃ x : Fin n → Bool, Proper x ∧ ∃ p, Legal p ∧
      literalCost (metricModel n adj) x p ≤ baseline (metricModel n adj) - k) := by
  simpa only [metric_gain] using positive_threshold (metricModel n adj) k hk

end BestSplitCuts
