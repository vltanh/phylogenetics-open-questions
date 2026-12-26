module
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace LinearGNJ

/-- Keys are represented by a finite order embedding into the natural numbers. -/
def cheaper (s : Finset ℕ) (x : ℕ) : Finset ℕ := s.filter (· < x)

def best (b : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun x => (cheaper s x).card < b)

/-- A correct partition step leaves b witnesses for each discarded element. -/
def Pruning (b : ℕ) (s kept : Finset ℕ) : Prop :=
  kept ⊆ s ∧ ∀ x ∈ s, x ∉ kept → b ≤ (cheaper kept x).card

def diversities (tiers : Finset ℕ) (quota : ℕ → ℕ) (rows : ℕ → Finset ℕ) : Finset ℕ :=
  tiers.biUnion (fun g => best (quota g) (rows g))

/-- Each split is indexed by the same canonical side across all trees. -/
def missing (reference parent : Finset ℕ) : ℕ := (reference \ parent).card

end LinearGNJ
-- END SHARED DEFINITIONS

namespace LinearGNJChallenge
open LinearGNJ

/-- Theorem 1. -/
theorem cutoff_prunes (b : ℕ) (s kept : Finset ℕ) (sub : kept ⊆ s)
    (cert : ∀ x ∈ s, x ∉ kept → b ≤ kept.card ∧ ∀ y ∈ kept, y < x) :
    Pruning b s kept := by
  sorry

/-- Theorem 1. -/
theorem merge_pruned (b : ℕ) (s kept future : Finset ℕ) (prune : Pruning b s kept) :
    best b (s ∪ future) = best b (kept ∪ future) := by
  sorry

/-- Theorem 1. -/
theorem stratified_pruning (tiers : Finset ℕ) (quota : ℕ → ℕ) (s kept future : ℕ → Finset ℕ)
    (h : ∀ g ∈ tiers, Pruning (quota g) (s g) (kept g)) :
    diversities tiers quota (fun g => s g ∪ future g) =
      diversities tiers quota (fun g => kept g ∪ future g) := by
  sorry

/-- Theorem 2. -/
theorem share_sum (d groups : ℕ) : groups * (d / groups) + d % groups = d := by
  sorry

/-- Theorem 3. -/
theorem one_split (ref parent : Finset ℕ) (e : ℕ) (fresh : e ∉ parent) :
    missing ref (insert e parent) = missing ref parent - (if e ∈ ref then 1 else 0) := by
  sorry

/-- Theorem 3. -/
theorem interval_lookup (s : Finset ℕ) (lo hi : ℕ) (bounds : s ⊆ Finset.Icc lo hi) :
    s = Finset.Icc lo hi ↔ s.card = (Finset.Icc lo hi).card := by
  sorry

end LinearGNJChallenge
