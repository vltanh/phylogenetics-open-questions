module

public import TripletMax.CladeDefs

@[expose] public section

namespace TripletMax

/-- Pruning leaves intersects each cluster with the target.
Erasing the empty cluster and taking a set contracts unary paths. -/
def restriction (t : Tree) (X : Clade) : Finset Clade :=
  ((clusters t).image fun B => B ∩ X).erase ∅

def gene (q : Triple) (r : Resolution) : Tree :=
  .fork (.fork (.leaf (cherryFirst q r)) (.leaf (cherrySecond q r)))
    (.leaf (outgroup q r))

def tipsRoot (q : Triple) : Finset Clade := {{q.a}, {q.b}, {q.c}, q.labels}

def nodeDup (t : Tree) (A B : Clade) : ℕ :=
  if lca t (A ∪ B) = lca t A ∨ lca t (A ∪ B) = lca t B then 1 else 0

/-- Edge length of the path between the LCA images of the two children. -/
def span (t : Tree) (A B : Clade) : ℕ :=
  depth t A + depth t B - 2 * depth t (A ∪ B)

def forks : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => forks l + forks r + 1

def duplications (t : Tree) : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => duplications t l + duplications t r + nodeDup t (leaves l) (leaves r)

def coalescence (t : Tree) : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => coalescence t l + coalescence t r + span t (leaves l) (leaves r)

inductive Goal where
  | D | L | DL | DC | RF
deriving DecidableEq

def dcWeight : Goal → ℕ
  | .D | .RF => 0
  | _ => 1

def dupWeight : Goal → ℕ
  | .D => 1
  | .L => 2
  | .DL => 3
  | _ => 0

def offset : Goal → ℕ
  | .L | .DL => 2
  | _ => 0

def linear (a b : ℕ) (t g : Tree) : ℕ :=
  a * coalescence t g + b * duplications t g

def utility (a b : ℕ) (t : Tree) (P : Family) : ℕ := (P.map (linear a b t)).sum

def eventCost (c : Goal) (t g : Tree) : ℕ :=
  if c = .RF then fullRF t g
  else linear (dcWeight c) (dupWeight c) t g - offset c * forks g

def total (c : Goal) (t : Tree) (P : Family) : ℕ :=
  (P.map (eventCost c t)).sum

def debit (c : Goal) (P : Family) : ℕ := offset c * (P.map forks).sum

def minusCost (c : Goal) (t : Tree) (u : Query) : ℕ :=
  eventCost c (gene u.taxa (induced t u.taxa)) (gene u.taxa u.resolution)

def minusTotal (c : Goal) (t : Tree) (P : Profile) : ℕ := (P.map (minusCost c t)).sum

def baseCost : Goal → ℕ
  | .DC => 4
  | _ => 0

def slope : Goal → ℕ
  | .D | .DC => 1
  | .L => 3
  | .DL => 4
  | .RF => 2

def tripThreshold (c : Goal) (m k : ℕ) : ℕ :=
  2 * m * baseCost c + slope c * (m + k)

def genes (P : Profile) : Family := P.map fun u => gene u.taxa u.resolution

def covers (X : Clade) (P : Family) : Prop := ∀ g ∈ P, leaves g ⊆ X

def species (P : Family) : Clade := (P.map leaves).foldr (· ∪ ·) ∅

end TripletMax
