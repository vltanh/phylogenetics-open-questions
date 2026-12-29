module
public import QuartetWidth.Results
public section
namespace QuartetWidthChallenge
open QuartetWidth

/-- Lemma 4 (connected representative occurrences). -/
theorem minimum_on_subcomponent (a : ℕ) (small big : Finset ℕ)
    (inside : a ∈ small) (nested : small ⊆ big) (h : IsLeastTaxon a big) :
    IsLeastTaxon a small := by
  exact QuartetWidth.minimum_on_subcomponent a small big inside nested h

/-- Lemmas 2 and 3 (a minimum across directions). -/
theorem union_representative {I : Type*} (parts : I → Finset ℕ) (idx : Finset I)
    (a : ℕ) (h : IsLeastTaxon a (idx.biUnion parts)) :
    ∃ i ∈ idx, IsLeastTaxon a (parts i) := by
  exact QuartetWidth.union_representative parts idx a h

/-- Lemma 4 (quartet bag coverage). -/
theorem quartet_covered {V A : Type*} [DecidableEq A] (bag : Finset V)
    (r : V → Finset A) (u v : V) (hu : u ∈ bag) (hv : v ∈ bag)
    (left right : Finset A) (hl : left ⊆ r u) (hr : right ⊆ r v) :
    left ∪ right ⊆ replaceBag bag r := by
  exact QuartetWidth.quartet_covered bag r u v hu hv left right hl hr

/-- Lemma 4 (expanded bag cardinality). -/
theorem bag_card {V A : Type*} [DecidableEq V] [DecidableEq A]
    (bag : Finset V) (r : V → Finset A) (d : ℕ) (h : ∀ v, (r v).card ≤ d) :
    (replaceBag bag r).card ≤ bag.card*d := by
  exact QuartetWidth.bag_card bag r d h

/-- Lemma 4 (width arithmetic). -/
theorem width_transfer (expanded old delta k : ℕ)
    (hbag : expanded ≤ old*delta) (hdisplay : old ≤ k+1) :
    expanded ≤ delta*(k+1) := by
  exact QuartetWidth.width_transfer expanded old delta k hbag hdisplay

/-- Theorem 1 (restriction-table decision recurrence). -/
theorem table_correct {S : Type*} (states : List S) (complete : ∀ s, s ∈ states)
    (node : Bags S) (s : S) : accepts states node s = true ↔ Assignment node s := by
  exact QuartetWidth.table_correct states complete node s

/-- Theorem 1 (state count recurrence). -/
theorem insert_state (n : ℕ) (hn : 3 ≤ n) :
    stateCount (n+1) = (2*n-3)*stateCount n := by
  exact QuartetWidth.insert_state n hn

/-- Theorem 1 (small state counts). -/
theorem small_states : stateCount 3 = 1 ∧ stateCount 4 = 3 ∧
    stateCount 5 = 15 ∧ stateCount 6 = 105 := by
  exact QuartetWidth.small_states

/-- Section 5 (separator widths). -/
theorem separator_bounds (w l s : ℕ) (left : l ≤ 2*w) (removed : s ≤ w) :
    l+s ≤ 3*w ∧ (3*w+1)+s ≤ 4*w+1 := by
  exact QuartetWidth.separator_bounds w l s left removed

end QuartetWidthChallenge
