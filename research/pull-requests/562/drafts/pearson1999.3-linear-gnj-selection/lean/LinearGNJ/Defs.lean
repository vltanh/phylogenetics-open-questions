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
