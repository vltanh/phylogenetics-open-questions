import Mathlib

/- Definitions shared verbatim with the standalone Palomar Challenge. -/
-- BEGIN SHARED DEFINITIONS
namespace BoundedDup

abbrev Path := List Bool

/-- Rooted full binary trees. Gene labels may repeat. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

def leaves {α : Type*} : Tree α → List α
  | .leaf a => [a]
  | .fork l r => leaves l ++ leaves r

def leafCount {α : Type*} : Tree α → ℕ
  | .leaf _ => 1
  | .fork l r => leafCount l + leafCount r

def innerCount {α : Type*} : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => innerCount l + innerCount r + 1

def All {α : Type*} (P : α → Prop) : Tree α → Prop
  | .leaf a => P a
  | .fork l r => All P l ∧ All P r

def leafSum {α : Type*} (f : α → ℕ) : Tree α → ℕ
  | .leaf a => f a
  | .fork l r => leafSum f l + leafSum f r

def copies {α : Type*} [DecidableEq α] (a : α) : Tree α → ℕ
  | .leaf b => if b = a then 1 else 0
  | .fork l r => copies a l + copies a r

def Unique {α : Type*} [DecidableEq α] (t : Tree α) : Prop :=
  ∀ a, copies a t ≤ 1

def Prefix (p q : Path) : Prop := ∃ tail, p ++ tail = q

/-- The LCA of two vertices in binary root-address coordinates. -/
def lcp : Path → Path → Path
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => if a = b then a :: lcp p q else []

/-- Image of the root under the conventional LCA reconciliation. -/
def rootImage {α : Type*} (loc : α → Path) : Tree α → Path
  | .leaf a => loc a
  | .fork l r => lcp (rootImage loc l) (rootImage loc r)

def event {α : Type*} (loc : α → Path) (l r : Tree α) : ℕ :=
  if lcp (rootImage loc l) (rootImage loc r) = rootImage loc l ∨
     lcp (rootImage loc l) (rootImage loc r) = rootImage loc r then 1 else 0

def cost {α : Type*} (loc : α → Path) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => cost loc l + cost loc r + event loc l r

/-- Replace each leaf of a binary joining plan by its input gene tree. -/
def flatten {α : Type*} : Tree (Tree α) → Tree α
  | .leaf t => t
  | .fork l r => .fork (flatten l) (flatten r)

def forestCost {α : Type*} (loc : α → Path) (b : Tree (Tree α)) : ℕ :=
  leafSum (cost loc) b

/-- Every joining vertex is witnessed by an actually shared species label. -/
def OverlapPlan {α : Type*} : Tree (Tree α) → Prop
  | .leaf _ => True
  | .fork l r => OverlapPlan l ∧ OverlapPlan r ∧
      ∃ a, a ∈ leaves (flatten l) ∧ a ∈ leaves (flatten r)

def CommonLabel {α : Type*} (a : α) (b : Tree (Tree α)) : Prop :=
  All (fun t => a ∈ leaves t) b

def Minimizes {ρ : Type*} (D : Set ρ) (f : ρ → ℕ) (x : ρ) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, f x ≤ f y

def MinimumValue {ρ : Type*} (D : Set ρ) (f : ρ → ℕ) (k : ℕ) : Prop :=
  (∃ x ∈ D, f x = k) ∧ ∀ x ∈ D, k ≤ f x

/-- Root addresses in a gene tree; for unique labels this is a species code. -/
def ownLoc {α : Type*} [DecidableEq α] : Tree α → α → Path
  | .leaf _, _ => []
  | .fork l r, a => if a ∈ leaves l then false :: ownLoc l a else true :: ownLoc r a

/-- Root-address codes of the actual species leaves, including occurrence labels. -/
def leafPaths {α : Type*} : Tree α → List (α × Path)
  | .leaf a => [(a, [])]
  | .fork l r =>
      (leafPaths l).map (fun ap => (ap.1, false :: ap.2)) ++
      (leafPaths r).map (fun ap => (ap.1, true :: ap.2))

/-- Allowed species codes are exactly codes of unique-label binary trees on X. -/
def SpeciesCodes {α : Type*} [DecidableEq α] (X : Finset α) : Set (α → Path) :=
  {loc | ∃ s : Tree α, Unique s ∧ (leaves s).toFinset = X ∧ loc = ownLoc s}

/-- Insert a new binary parent at address e, placing the old subtree on its
    false branch. A species not used by the genes can occupy the true branch. -/
def expand : Path → Path → Path
  | [], p => false :: p
  | _ :: _, [] => []
  | a :: e, b :: p => b :: (if a = b then expand e p else p)

def expandMany : List Path → Path → Path
  | [], p => p
  | e :: es, p => expandMany es (expand e p)

def apparentEvent {α : Type*} [DecidableEq α] (l r : Tree α) : ℕ :=
  if ((leaves l).toFinset ∩ (leaves r).toFinset).Nonempty then 1 else 0

def apparentCount {α : Type*} [DecidableEq α] : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => apparentCount l + apparentCount r + apparentEvent l r

end BoundedDup
-- END SHARED DEFINITIONS
