module
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace QuartetWidth

/-- Bags expanded by directional representative taxa. -/
def replaceBag {V A : Type*} [DecidableEq A] (bag : Finset V)
    (representatives : V → Finset A) : Finset A := bag.biUnion representatives

/-- Representatives are the least taxon in their directional component. -/
def IsLeastTaxon (a : ℕ) (component : Finset ℕ) : Prop :=
  a ∈ component ∧ ∀ b ∈ component, a ≤ b

/-- A binarized tree decomposition. States are binary topologies; local
    predicates encode assigned quartets and links compare separator restrictions.
    The Boolean table semantics does not require a decision oracle. -/
inductive Bags (S : Type*) where
  | leaf (localOK : S → Bool)
  | fork (localOK : S → Bool) (left right : Bags S) (lm rm : S → S → Bool)

def accepts {S : Type*} (states : List S) : Bags S → S → Bool
  | .leaf ok, s => ok s
  | .fork ok l r lm rm, s =>
      ok s && states.any (fun u => lm s u && accepts states l u) &&
        states.any (fun u => rm s u && accepts states r u)

/-- A legal assignment to every individual bag, including actual witnesses
    at both children of each decomposition node. -/
inductive Assignment {S : Type*} : Bags S → S → Prop where
  | leaf (ok : S → Bool) (s : S) (h : ok s = true) : Assignment (.leaf ok) s
  | fork (ok : S → Bool) (l r : Bags S) (lm rm : S → S → Bool)
      (s u v : S) (h : ok s = true) (hu : lm s u = true) (hv : rm s v = true)
      (left : Assignment l u) (right : Assignment r v) :
      Assignment (.fork ok l r lm rm) s

/-- Edge insertion count for unrooted binary states on a labelled bag. -/
def stateCount : ℕ → ℕ
  | 0 => 1
  | n+1 => if n < 3 then 1 else (2*n-3)*stateCount n

end QuartetWidth
-- END SHARED DEFINITIONS

namespace QuartetWidthChallenge
open QuartetWidth

/-- Lemma 4 (connected representative occurrences). -/
theorem minimum_on_subcomponent (a : ℕ) (small big : Finset ℕ)
    (inside : a ∈ small) (nested : small ⊆ big) (h : IsLeastTaxon a big) :
    IsLeastTaxon a small := by
  sorry

/-- Lemmas 2 and 3 (a minimum across directions). -/
theorem union_representative {I : Type*} (parts : I → Finset ℕ) (idx : Finset I)
    (a : ℕ) (h : IsLeastTaxon a (idx.biUnion parts)) :
    ∃ i ∈ idx, IsLeastTaxon a (parts i) := by
  sorry

/-- Lemma 4 (quartet bag coverage). -/
theorem quartet_covered {V A : Type*} [DecidableEq A] (bag : Finset V)
    (r : V → Finset A) (u v : V) (hu : u ∈ bag) (hv : v ∈ bag)
    (left right : Finset A) (hl : left ⊆ r u) (hr : right ⊆ r v) :
    left ∪ right ⊆ replaceBag bag r := by
  sorry

/-- Lemma 4 (expanded bag cardinality). -/
theorem bag_card {V A : Type*} [DecidableEq V] [DecidableEq A]
    (bag : Finset V) (r : V → Finset A) (d : ℕ) (h : ∀ v, (r v).card ≤ d) :
    (replaceBag bag r).card ≤ bag.card*d := by
  sorry

/-- Lemma 4 (width arithmetic). -/
theorem width_transfer (expanded old delta k : ℕ)
    (hbag : expanded ≤ old*delta) (hdisplay : old ≤ k+1) :
    expanded ≤ delta*(k+1) := by
  sorry

/-- Theorem 1 (restriction-table decision recurrence). -/
theorem table_correct {S : Type*} (states : List S) (complete : ∀ s, s ∈ states)
    (node : Bags S) (s : S) : accepts states node s = true ↔ Assignment node s := by
  sorry

/-- Theorem 1 (state count recurrence). -/
theorem insert_state (n : ℕ) (hn : 3 ≤ n) :
    stateCount (n+1) = (2*n-3)*stateCount n := by
  sorry

/-- Theorem 1 (small state counts). -/
theorem small_states : stateCount 3 = 1 ∧ stateCount 4 = 3 ∧
    stateCount 5 = 15 ∧ stateCount 6 = 105 := by
  sorry

/-- Section 5 (separator widths). -/
theorem separator_bounds (w l s : ℕ) (left : l ≤ 2*w) (removed : s ≤ w) :
    l+s ≤ 3*w ∧ (3*w+1)+s ≤ 4*w+1 := by
  sorry

end QuartetWidthChallenge
