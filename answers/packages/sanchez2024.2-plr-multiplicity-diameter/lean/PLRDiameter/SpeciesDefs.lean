module

public import PLRDiameter.Defs

@[expose] public section

namespace PLRDiameter

/-- An explicit finite rooted binary species tree. Leaf identities are their
root-to-leaf paths; choosing a left/right order imposes no topological restriction. -/
inductive SpeciesShape where
  | tip
  | fork (left right : SpeciesShape)
  deriving DecidableEq

namespace SpeciesShape

def leaves : SpeciesShape → Path → List Path
  | .tip, p => [p]
  | .fork l r, p => leaves l (p ++ [false]) ++ leaves r (p ++ [true])

def vertices : SpeciesShape → Path → List Path
  | .tip, p => [p]
  | .fork l r, p => p :: (vertices l (p ++ [false]) ++ vertices r (p ++ [true]))

def leafSet (S : SpeciesShape) : Finset Path := (S.leaves []).toFinset

abbrev Gene := Path × Nat

def assignment (g : Gene) : Path := g.1

/-- The complete, uniquely named gene list, including empty species. -/
def genes : SpeciesShape → Path → (Path → Nat) → List Gene
  | .tip, p, c => (List.range (c p)).map (fun i => (p, i))
  | .fork l r, p, c => genes l (p ++ [false]) c ++ genes r (p ++ [true]) c

def total (S : SpeciesShape) (p : Path) (c : Path → Nat) : Nat :=
  (S.genes p c).length

def occupied : SpeciesShape → Path → (Path → Nat) → Nat
  | .tip, p, c => if 0 < c p then 1 else 0
  | .fork l r, p, c => occupied l (p ++ [false]) c + occupied r (p ++ [true]) c

/-- Capacity summed over the edges strictly below the current species root. -/
def belowCapacity : SpeciesShape → Path → (Path → Nat) → Nat
  | .tip, _, _ => 0
  | .fork l r, p, c =>
      (l.total (p ++ [false]) c - 1) + l.belowCapacity (p ++ [false]) c +
      (r.total (p ++ [true]) c - 1) + r.belowCapacity (p ++ [true]) c

/-- A pure-species binary duplication tree containing genes 0,...,n. -/
def copies (p : Path) : Nat → GeneTree Gene
  | 0 => .leaf (p, 0)
  | n + 1 => .node p .duplication [copies p n, .leaf (p, n + 1)]

/-- Grafting handles absent species by deleting empty branches and suppressing
unary vertices. A branching represented species vertex is a speciation. -/
def graft : SpeciesShape → Path → (Path → Nat) → Option (GeneTree Gene)
  | .tip, p, c => match c p with
      | 0 => none
      | n + 1 => some (copies p n)
  | .fork l r, p, c =>
      match graft l (p ++ [false]) c, graft r (p ++ [true]) c with
      | none, none => none
      | some g, none => some g
      | none, some h => some h
      | some g, some h => some (.node p .speciation [g, h])

end SpeciesShape

end PLRDiameter
