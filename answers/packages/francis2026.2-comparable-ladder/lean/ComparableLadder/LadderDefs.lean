module

public import ComparableLadder.CandidateDefs

@[expose] public section

namespace ComparableLadder

/-- A rooted directed graph on natural-number identifiers with a height function. -/
structure Net where
  root : ℕ
  edge : ℕ → ℕ → Prop
  rank : ℕ → ℕ
  X : Finset ℕ

namespace Net

def retic (N : Net) (r : ℕ) : Prop :=
  ∃ p q, N.edge p r ∧ N.edge q r ∧ p ≠ q

structure pair (N : Net) (p q r : ℕ) : Prop where
  left : N.edge p q
  right : N.edge p r
  ne : q ≠ r
  only : ∀ i, N.edge p i → i = q ∨ i = r

/-- An allowed path includes both endpoints. -/
inductive path (N : Net) (S : Set ℕ) (a : ℕ) : ℕ → Prop
  | refl (h : a ∈ S) : path N S a a
  | step {u v : ℕ} (prior : path N S a u) (arc : N.edge u v) (last : v ∈ S) : path N S a v

def reaches (N : Net) (a b : ℕ) : Prop := N.path Set.univ a b

/-- Each arc of a tree path enters a nonreticulate vertex. -/
inductive tree (N : Net) (a : ℕ) : ℕ → Prop
  | refl : tree N a a
  | step {u v : ℕ} (prior : tree N a u) (arc : N.edge u v) (single : ¬N.retic v) : tree N a v

/-- A root path to the excluded leaf avoids the two branches of the cluster. -/
def displays (N : Net) (a b c : ℕ) : Prop :=
  ∃ w : ℕ, ∃ S : Set ℕ, N.path S N.root c ∧ N.path Sᶜ w a ∧ N.path Sᶜ w b

def visible (N : Net) (x l : ℕ) : Prop :=
  ∀ S : Set ℕ, N.path S N.root l → x ∈ S

/-- Local hypotheses of the comparable-near-sibling class.
The visibility condition follows from the tree-child property in finite networks. -/
structure normal (N : Net) : Prop where
  growth : ∀ {u v}, N.edge u v → N.rank u < N.rank v
  first : ∀ u, ¬ N.edge u N.root
  rooted : ∀ {u v}, N.edge u v → N.reaches N.root u
  leaves : ∀ l ∈ N.X, N.reaches N.root l
  noLeafRetic : ∀ l ∈ N.X, ¬ N.retic l
  parents : ∀ {p q r}, N.edge p r → N.edge q r → p ≠ q → ∀ u, N.edge u r → u = p ∨ u = q
  terminal : ∀ {l v}, l ∈ N.X → ¬ N.edge l v
  binary : ∀ {p u}, N.edge p u → ¬ N.retic p → ∃ v, N.pair p u v
  single : ∀ {p u v}, N.retic p → N.edge p u → N.edge p v → u = v
  child : ∀ {p u v}, N.pair p u v → N.retic v → ¬ N.retic u
  unstack : ∀ {u v}, N.edge u v → N.retic u → ¬ N.retic v
  visible : ∀ {u}, N.reaches N.root u → ∃ d ∈ N.X, N.tree u d
  incomparable : ∀ {p q r}, N.edge p r → N.edge q r → p ≠ q → ¬ N.reaches p q
  separated : ∀ {p q r}, N.edge p q → N.edge q r → N.retic r → ¬ N.retic p
  comparable : ∀ {p q r s}, N.pair p q r → N.edge q s → N.retic r → N.retic s →
    N.reaches r s ∨ N.reaches s r

/-- A path to b with a reticulation on each side arc, nested in ancestry order. -/
inductive ladder (N : Net) (b : ℕ) : ℕ → ℕ → Prop
  | bottom {p r : ℕ} (e : N.pair p b r) (hr : N.retic r) : ladder N b p r
  | extend {p q r s : ℕ} (e : N.pair p q r) (hr : N.retic r)
      (lower : ladder N b q s) (order : N.reaches r s) : ladder N b p r

end Net

end ComparableLadder
