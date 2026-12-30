module

public import Mathlib

@[expose] public section

/-! Literal rooted binary trees, extra-lineage scores and consensus factors. -/
namespace MdcKernel

-- BEGIN SHARED DEFINITIONS
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α
  deriving DecidableEq

variable {α : Type*} [DecidableEq α]

def leaves : Tree α → Finset α
  | .leaf a => {a}
  | .node l r => leaves l ∪ leaves r

def Valid : Tree α → Prop
  | .leaf _ => True
  | .node l r => Valid l ∧ Valid r ∧ Disjoint (leaves l) (leaves r)

/-- All vertex clades, including singleton clades and the root clade. -/
def clades : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .node l r => insert (leaves l ∪ leaves r) (clades l ∪ clades r)

/-- Number of maximal subtrees of `g` whose leaf sets lie in `a`. -/
def lineages : Tree α → Finset α → ℕ
  | .leaf x, a => if x ∈ a then 1 else 0
  | .node l r, a =>
      if leaves l ∪ leaves r ⊆ a then 1 else lineages l a + lineages r a

/-- Extra lineages on a species-tree cluster. -/
def extra (g : Tree α) (a : Finset α) : ℕ := lineages g a - 1

/-- For single-copy inputs on the same labels the singleton and root terms vanish. -/
def dc (g s : Tree α) : ℕ := ∑ a ∈ clades s, extra g a

def total {ι : Type*} [Fintype ι] (g : ι → Tree α) (s : Tree α) : ℕ :=
  ∑ i, dc (g i) s

/-- The all-clade strict consensus. The index `i₀` supplies a finite carrier. -/
def common {ι : Type*} [Fintype ι] (g : ι → Tree α) (i₀ : ι) :
    Finset (Finset α) :=
  (clades (g i₀)).filter (fun a => ∀ i, a ∈ clades (g i))

def deficit {ι : Type*} [Fintype ι] (g : ι → Tree α) (i₀ : ι) : ℕ :=
  (clades (g i₀)).card - (common g i₀).card

/-- A common binary skeleton is a rooted binary tree over block identifiers.
Replacing each skeleton leaf by a block tree regrafts disjoint factors. -/
def subst {β : Type*} (t : Tree β) (f : β → Tree α) : Tree α :=
  match t with
  | .leaf b => f b
  | .node l r => .node (subst l f) (subst r f)

/-- A finite optimization problem over local resolutions. Scores below are
literal extra-lineage scores. The candidate sets are explicitly supplied. -/
def LocalMinimum {ι : Type*} [Fintype ι] (g : ι → Tree α)
    (candidates : Finset (Tree α)) (s : Tree α) : Prop :=
  s ∈ candidates ∧ ∀ t ∈ candidates, total g s ≤ total g t
-- END SHARED DEFINITIONS

end MdcKernel
