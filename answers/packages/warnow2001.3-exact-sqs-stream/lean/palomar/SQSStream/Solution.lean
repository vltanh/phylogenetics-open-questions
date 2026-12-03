import SQSStream.Edges
import SQSStream.Sweep

open SQSStream

namespace SQSStreamChallenge

/-- Lemma 1. Exactly the final edge of a four-set emits it. -/
theorem emits_iff_last {X : Type*} [DecidableEq X] (rank : Edge X → ℕ)
    (hinj : injectiveOnEdges rank) (B : Finset X) (hB : B.card = 4) (e : Edge X) :
    EmitsAt rank B e ↔ e ∈ B.powersetCard 2 ∧
      ∀ f ∈ B.powersetCard 2, rank f ≤ rank e := by
  exact SQSStream.emits_iff_last rank hinj B hB e

/-- Lemma 1. Every four-set has a unique emitting edge. -/
theorem emits_once {X : Type*} [DecidableEq X] (rank : Edge X → ℕ)
    (hinj : injectiveOnEdges rank) (B : Finset X) (hB : B.card = 4) :
    ∃! e : Edge X, EmitsAt rank B e := by
  exact SQSStream.emits_once rank hinj B hB

/-- Lemma 1. In a distance-monotone edge order the emission has the quartet diameter. -/
theorem emitted_diameter {X : Type*} [DecidableEq X] (rank : Edge X → ℕ)
    (d : Edge X → ℝ) (hinj : injectiveOnEdges rank)
    (hmon : monotoneOnEdges rank d) (B : Finset X) (e : Edge X)
    (he : EmitsAt rank B e) :
    diameter d B = (d e : WithBot ℝ) := by
  exact SQSStream.emitted_diameter rank d hinj hmon B e he

/-- Theorem 1. Before a batch the conflicts of smaller level have all been discarded. -/
theorem before_batch {Q : Type*} [Fintype Q] {p : ℕ} (level : Q → ℕ)
    (agree : Fin p → Q → Bool) (i : Fin p) (w : ℕ) :
    (∀ q : Q, level q < w → agree i q = true) ↔
      (w : WithTop ℕ) ≤ firstFailure level agree i := by
  exact SQSStream.before_batch level agree i w

/-- Theorem 1. After a complete batch even the equal-level conflicts are discarded. -/
theorem after_batch {Q : Type*} [Fintype Q] {p : ℕ} (level : Q → ℕ)
    (agree : Fin p → Q → Bool) (i : Fin p) (w : ℕ) :
    (∀ q : Q, level q ≤ w → agree i q = true) ↔
      (w : WithTop ℕ) < firstFailure level agree i := by
  exact SQSStream.after_batch level agree i w

/-- Theorem 1. If everyone fails in a tied batch, return its smallest prior index. -/
theorem all_fail_in_batch {Q : Type*} {p : ℕ} (agree : Fin p → Q → Bool)
    (b : Batch Q) (bs : List (Batch Q)) (i j : Fin p) (rest : List (Fin p))
    (h : survivors agree (i :: j :: rest) b.2 = []) :
    sweep agree (b :: bs) (i :: j :: rest) = some i := by
  simp [sweep, h]

/-- Theorem 1. The output is the first candidate with maximum conflict level. -/
theorem sweep_winner {Q : Type*} [Fintype Q] {p : ℕ} (hp : 0 < p)
    (level : Q → ℕ) (agree : Fin p → Q → Bool)
    (batches : List (Batch Q)) (hb : OrderedComplete level batches) :
    ∃ i : Fin p, sweep agree batches (List.finRange p) = some i ∧
      IsWinner level agree i := by
  exact SQSStream.sweep_winner hp level agree batches hb

end SQSStreamChallenge
