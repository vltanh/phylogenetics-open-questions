import IndelColumns.Model

open scoped BigOperators Matrix

namespace IndelColumnsDraft
open IndelColumns

variable {S A O : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]

theorem tree_law_good {k : ℕ} (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (g l : Fin k → ℝ)
    (emit : O × Masks k → A → ℝ) (blank : A)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : originConditions r iota choices)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hl : ∀ i, 0 ≤ l i ∧ l i < 1)
    (he : ∀ s a, 0 ≤ emit s a) (hs : ∀ s, (∑ a, emit s a) = 1) :
    Good (treeLaw r p iota choices g l emit blank) := by
  sorry

theorem root_length_geometric (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hq : originConditions r iota choices) (n : ℕ) :
    fibre (rootLengthLaw r p iota choices) (List.replicate n true) =
      (1 - p) * p^n := by
  sorry

theorem adjacent_deletion_joint (g l : ℝ) :
    g * maskStep g l true true = g^2 + l * g * (1 - g) := by
  unfold maskStep maskStationary
  simp only [if_true]
  ring

theorem visible_closure (q : WordLaw S A) (hq : Good q) (w : List A)
    (hw : ∀ a ∈ w, a ≠ q.blank) :
    fibre q w = wordMass q (interleave q (closure q) w) := by
  sorry

theorem visible_normalization (q : WordLaw S A) (hq : Good q) :
    (∑' w : List A, fibre q w) = 1 := by
  sorry

theorem bounded_hidden_runs (q : WordLaw S A) (hq : Good q) (w : List A)
    (hw : ∀ a ∈ w, a ≠ q.blank) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hu : ∀ s, (∑ t, event q q.blank s t) ≤ u) (j : ℕ) :
    0 ≤ fibre q w - wordMass q (interleave q (series q j) w) ∧
      fibre q w - wordMass q (interleave q (series q j) w) ≤
        (w.length + 1 : ℝ) * u^(j + 1) := by
  sorry

theorem anchored_dimension {k : ℕ} (p : ℝ) (g l : Fin k → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hgl : openMaskParameters g l)
    (left : Matrix (Masks k) S ℝ) (right : Matrix S (Masks k) ℝ)
    (hfact : left * right = anchoredTwo p g l) :
    2^k ≤ Fintype.card S := by
  sorry

theorem erased_dimension {k : ℕ} (hk : 0 < k) (p : ℝ) (g l : Fin k → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hgl : openMaskParameters g l)
    (left : Matrix (VisibleMasks k) S ℝ) (right : Matrix S (VisibleMasks k) ℝ)
    (hfact : left * right = erasedTwo p g l) :
    2^k - 1 ≤ Fintype.card S := by
  sorry

end IndelColumnsDraft
