module

public import OrdinalLCA.Base

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Cell

def span (w : ℕ) := if w = 1 then 2 else 6 * (w - 2) + 6

def boundary (w : ℕ) := if w = 1 then 1 else 4 * (w - 2) + 4

def mark (w j : ℕ) := w - 1 + j

def tip (w j : ℕ) := boundary w + j

def guard (w j : ℕ) := boundary w + w + j

def hybrid (w i : ℕ) : Prop :=
  2 ≤ w ∧ 2 * (w - 2) + 3 ≤ i ∧ i ≤ 4 * (w - 2) + 3 ∧ i % 2 = 1

def arc (w i j : ℕ) : Prop :=
  let r := w - 2
  (w = 1 ∧ i = 0 ∧ (j = 1 ∨ j = 2)) ∨
  (2 ≤ w ∧ ((i ≤ r ∧ (j = i + r + 1 ∨ (i < r ∧ j = i + 1) ∨
    (i = r ∧ j = 2*r + 2))) ∨
    (r+1 ≤ i ∧ i ≤ 2*r + 2 ∧ (j = i + 3*r + 3 ∨ (i = r+1 ∧ j = 2*r + 3) ∨
      (r+1 < i ∧ j = 2*i - 1))) ∨
    (2*r + 3 ≤ i ∧ i ≤ 4*r + 3 ∧ ((i < 4*r + 3 ∧ j = i+1) ∨
      (i = 4*r + 3 ∧ j = 6*r + 6) ∨ (i % 2 = 0 ∧ 2*j = 8*r + 8 + i)))))

variable {w i j : ℕ}

lemma boundaries (_hw : 0 < w) : 0 < boundary w ∧ boundary w < span w := by
  unfold boundary span
  split <;> omega

lemma span_pos (hw : 0 < w) : 0 < span w := lt_trans (boundaries hw).1 (boundaries hw).2

lemma arc_info (h : arc w i j) : i < j ∧ i < boundary w ∧ j ≤ span w := by
  unfold arc at h
  unfold boundary span
  split <;> omega

lemma marker_tip (hj : j < w) :
    mark w j < boundary w ∧ boundary w ≤ tip w j ∧ tip w j < span w ∧
      arc w (mark w j) (tip w j) ∧ ¬ hybrid w (tip w j) := by
  unfold tip mark boundary span arc hybrid
  split <;> omega

lemma guard_tip (hj : j < w - 2) :
    boundary w ≤ guard w j ∧ guard w j < span w := by
  unfold guard boundary span
  split <;> omega

lemma marker_next (hj : j < w) (ha : arc w (mark w j) i) (hne : i ≠ tip w j) :
    ∀ k < w, mark w k < i := by
  intro k hk
  unfold tip boundary at hne
  unfold mark arc at ha
  unfold mark
  split at hne <;> omega

lemma internal_next (hw : 0 < w) (hi : i < boundary w) :
    ∃ j, arc w i j ∧ (j < boundary w ∨ j = span w) := by
  unfold boundary at hi
  unfold boundary span
  by_cases he : w = 1
  · rw [ite_eq_left he] at hi
    exact ⟨2, by unfold arc; split_ifs; omega⟩
  let r := w-2
  by_cases h : i ≤ r
  · exact ⟨i + r + 1, by unfold arc; split_ifs; omega⟩
  by_cases h' : i = r+1
  · exact ⟨2*r+3, by unfold arc; split_ifs; omega⟩
  by_cases h'' : i ≤ 2*r+2
  · exact ⟨2*i-1, by unfold arc; split_ifs; omega⟩
  rw [ite_eq_right he] at hi
  by_cases hz : i = 4*r+3
  · exact ⟨6*r+6, by unfold arc; split_ifs; omega⟩
  exact ⟨i+1, by unfold arc; split_ifs; omega⟩

end Cell
end OrdinalLCA
