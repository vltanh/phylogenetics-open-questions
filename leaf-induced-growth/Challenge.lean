module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Prod

/-! # Leaf-induced shapes of a binary phylogenetic tree
A host is a rooted full binary tree. Leaf labels and left/right order are forgotten
when its restrictions are counted. Each possible output is represented by a natural
number. Zero is the leaf. A positive code uniquely specifies an unordered pair
of child codes by sorting before applying the injective natural-number pairing. -/
@[expose] public section
namespace LeafGrowth

/-- A binary host. Ordering its two branches has no effect on its deck. -/
inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving DecidableEq, Repr

/-- Number of sampled taxa in the full host. -/
def leaves : Tree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r

/-- Code for joining two unordered rooted shapes under a new root. -/
def fork (a b : ℕ) : ℕ := Nat.pair (min a b) (max a b) + 1

/-- Nonempty restrictions of a join: keep leaves on one or on both sides. -/
def merge (A B : Finset ℕ) : Finset ℕ :=
  A ∪ B ∪ (A ×ˢ B).image (fun q => fork q.1 q.2)

/-- Distinct unlabelled shapes induced by nonempty samples of leaves. -/
def deck : Tree → Finset ℕ
  | .leaf => {0}
  | .node l r => merge (deck l) (deck r)

/-- Largest number of distinct restricted shapes in any host with n leaves.
The supremum is taken in the reals so that its nth root has the usual meaning. -/
noncomputable def extremal (n : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ t : Tree, leaves t = n ∧ s = (deck t).card}

/-- The exponential growth rate of the largest support of a leaf-induced deck. -/
theorem exact_growth :
    Filter.Tendsto (fun n : ℕ => (extremal n) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds ((65 : ℝ) ^ (1 / 10 : ℝ))) := by
  sorry
end LeafGrowth
