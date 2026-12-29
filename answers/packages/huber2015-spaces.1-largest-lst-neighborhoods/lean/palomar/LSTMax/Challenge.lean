import Std

/-!
# Block-tree encoding of binary unrooted level-1 networks

A leaf is distinguished as the root, and is not included in `Block.leaves`.
Contract every cycle, orient away from that leaf, and order the children.
An ordinary internal vertex has two children.  A cycle of length `r + 3`
has two distinguished children and a forest of length `r`.

The LST neighborhood score below is the expression in Theorem 3 of
Huber--Linz--Moulton--Wu (2016).  This project proves its exact maximum
directly on the block grammar; the published identification with the
number of distinct LST neighbors is an explicit external dependency.
-/

namespace LSTMax

mutual
inductive Block where
  | leaf : Block
  | fork : Block → Block → Block
  | cycle : Block → Block → Forest → Block
  deriving Repr
inductive Forest where
  | nil : Forest
  | cons : Block → Forest → Forest
  deriving Repr
end

def Forest.length : Forest → Nat
  | .nil => 0
  | .cons _ f => f.length + 1

/-- All fields count local features of the represented block tree.
`roots` counts cycle roots (one or zero on a block); `debt` records the
unused child slots at ordinary vertices after accounting for cycle roots. -/
structure Counts where
  leaves : Nat := 0
  ordinary : Nat := 0
  cycles : Nat := 0
  triangles : Nat := 0
  squares : Nat := 0
  excess : Nat := 0
  links : Nat := 0
  roots : Nat := 0
  debt : Nat := 0
  deriving Repr, DecidableEq

def Counts.add (x y : Counts) : Counts where
  leaves := x.leaves + y.leaves
  ordinary := x.ordinary + y.ordinary
  cycles := x.cycles + y.cycles
  triangles := x.triangles + y.triangles
  squares := x.squares + y.squares
  excess := x.excess + y.excess
  links := x.links + y.links
  roots := x.roots + y.roots
  debt := x.debt + y.debt

def Counts.fork (x y : Counts) : Counts :=
  { x.add y with
    ordinary := x.ordinary + y.ordinary + 1
    roots := 0
    debt := x.debt + y.debt + (1 - x.roots) + (1 - y.roots) }

def Counts.cycle (r : Nat) (x : Counts) : Counts :=
  { x with
    cycles := x.cycles + 1
    triangles := x.triangles + if r = 0 then 1 else 0
    squares := x.squares + if r = 1 then 1 else 0
    excess := x.excess + (r - 2)
    links := x.links + x.roots
    roots := 1 }

mutual
def Block.counts : Block → Counts
  | .leaf => { leaves := 1 }
  | .fork a b => Counts.fork a.counts b.counts
  | .cycle a b f => Counts.cycle f.length ((a.counts.add b.counts).add f.counts)
def Forest.counts : Forest → Counts
  | .nil => {}
  | .cons a f => a.counts.add f.counts
end

def Block.taxa (T : Block) : Nat := T.counts.leaves + 1

/-- The known LST neighborhood cardinality expression, over the integers
so that its definition does not silently truncate subtraction. -/
def Block.score (T : Block) : Int :=
  2 * (T.taxa : Int) - 6 + 6 * T.counts.cycles - 5 * T.counts.triangles
    - 2 * T.counts.squares - 2 * T.counts.links + T.counts.ordinary

def Block.deficit (T : Block) : Nat :=
  T.counts.ordinary + T.counts.triangles + 2 * T.counts.excess + 2 * T.counts.links

def Block.waste (T : Block) : Nat := T.counts.debt + (1 - T.counts.roots)

mutual
def Block.goodCycles : Block → Prop
  | .leaf => True
  | .fork a b => a.goodCycles ∧ b.goodCycles
  | .cycle a b f =>
      (f.length = 1 ∨ f.length = 2) ∧ a.goodCycles ∧ b.goodCycles ∧ f.goodCycles
def Forest.goodCycles : Forest → Prop
  | .nil => True
  | .cons a f => a.goodCycles ∧ f.goodCycles
end

def bound (n : Nat) : Int := 4 * (n : Int) - 10 - ((n + 1) / 7 : Nat)

def Block.isExtremalForm (T : Block) : Prop :=
  T.goodCycles ∧ T.counts.links = 0 ∧ T.counts.ordinary = (T.taxa + 1) / 7

end LSTMax

namespace LSTMax

def square : Block := .cycle .leaf .leaf (.cons .leaf .nil)

def pentagon : Block := .cycle .leaf .leaf (.cons .leaf (.cons .leaf .nil))

/-- Seven seeds, with respectively four through ten taxa. -/
def seed : Nat → Block
  | 0 => square
  | 1 => pentagon
  | 2 => .cycle (.fork .leaf .leaf) .leaf (.cons .leaf (.cons .leaf .nil))
  | 3 => .cycle (.fork square .leaf) .leaf (.cons .leaf .nil)
  | 4 => .cycle (.fork pentagon .leaf) .leaf (.cons .leaf .nil)
  | 5 => .cycle (.fork pentagon .leaf) .leaf (.cons .leaf (.cons .leaf .nil))
  | _ => .cycle (.fork square pentagon) .leaf (.cons .leaf .nil)

/-- Wrap a block in a new pentagon joined through one ordinary vertex to
the old block and one further pentagon.  This adds seven taxa. -/
def extend (T : Block) : Block :=
  .cycle (.fork T pentagon) .leaf (.cons .leaf (.cons .leaf .nil))

def grow : Nat → Block → Block
  | 0, T => T
  | k + 1, T => extend (grow k T)

/-- The explicit maximizer on `n ≥ 4` taxa. -/
def witness (n : Nat) : Block := grow ((n - 4) / 7) (seed ((n - 4) % 7))

end LSTMax

namespace LSTMaxChallenge
open LSTMax

theorem score_le_bound (T : Block) : T.score ≤ bound T.taxa := by
  sorry

theorem score_eq_bound_iff (T : Block) :
    T.score = bound T.taxa ↔ T.isExtremalForm := by
  sorry

theorem near_maximal_obstructions (T : Block) (g : Nat)
    (h : bound T.taxa - T.score ≤ (g : Int)) :
    3 * T.waste + T.counts.squares + 9 * T.counts.triangles
      + 13 * T.counts.excess + 11 * T.counts.links ≤ 7 * g + 6 := by
  sorry

theorem extremal_residue (T : Block) (h : T.score = bound T.taxa) :
    3 * T.waste + T.counts.squares + (T.taxa + 1) % 7 = 6 := by
  sorry

theorem maximum_and_characterization (n : Nat) (hn : 4 ≤ n) :
    (∀ T : Block, T.taxa = n → T.score ≤ bound n) ∧
    (witness n).taxa = n ∧ (witness n).score = bound n ∧
    (∀ T : Block, T.taxa = n →
      (T.score = bound n ↔
        T.goodCycles ∧ T.counts.links = 0 ∧ T.counts.ordinary = (n + 1) / 7)) := by
  sorry

theorem three_taxa_iff (T : Block) :
    T.taxa = 3 ↔ T = .fork .leaf .leaf ∨ T = .cycle .leaf .leaf .nil := by
  sorry

theorem three_taxa_score (T : Block) (h : T.taxa = 3) : T.score = 1 := by
  sorry

end LSTMaxChallenge
