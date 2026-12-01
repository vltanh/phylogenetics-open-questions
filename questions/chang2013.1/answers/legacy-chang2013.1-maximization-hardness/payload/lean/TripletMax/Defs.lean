import Mathlib

/-! Concrete binary trees, LCA addresses, rooted triplets, and their scores.
No theorem declarations or extra axioms occur in this file. -/

-- BEGIN SHARED DEFINITIONS
namespace TripletMax

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
deriving DecidableEq

def leaves : Tree → Finset ℕ
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

def WellFormed : Tree → Prop
  | .leaf _ => True
  | .fork l r => WellFormed l ∧ WellFormed r ∧ Disjoint (leaves l) (leaves r)

/-- The LCA is an address in the actual recursive tree. `false` means left.
Only nonempty subsets of the tree's leaf set are used in the results. -/
def lca : Tree → Finset ℕ → List Bool
  | .leaf _, _ => []
  | .fork l r, A =>
      if A ⊆ leaves l then false :: lca l A
      else if A ⊆ leaves r then true :: lca r A
      else []

inductive Resolution where
  | ab | ac | bc
deriving DecidableEq, Fintype

def next : Resolution → Resolution
  | .ab => .ac | .ac => .bc | .bc => .ab

def prev : Resolution → Resolution
  | .ab => .bc | .ac => .ab | .bc => .ac

/-- Increasing labels give each unordered taxon triple one representation. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  hab : a < b
  hbc : b < c
deriving DecidableEq

def Triple.labels (q : Triple) : Finset ℕ := {q.a, q.b, q.c}

def cherry (q : Triple) : Resolution → Finset ℕ
  | .ab => {q.a, q.b}
  | .ac => {q.a, q.c}
  | .bc => {q.b, q.c}

def cherryFirst (q : Triple) : Resolution → ℕ
  | .ab => q.a | .ac => q.a | .bc => q.b

def cherrySecond (q : Triple) : Resolution → ℕ
  | .ab => q.b | .ac => q.c | .bc => q.c

def outgroup (q : Triple) : Resolution → ℕ
  | .ab => q.c | .ac => q.b | .bc => q.a

/-- The induced triplet, computed from actual LCA addresses. -/
def induced (t : Tree) (q : Triple) : Resolution :=
  if lca t {q.a, q.b} ≠ lca t q.labels then .ab
  else if lca t {q.a, q.c} ≠ lca t q.labels then .ac
  else .bc

/-- LCA-mapping duplication count of the two internal gene-tree vertices.
The first summand is the cherry vertex; the second is the gene-tree root. -/
def dup (t : Tree) (q : Triple) (r : Resolution) : ℕ :=
  (if lca t (cherry q r) = lca t {cherryFirst q r} ∨
      lca t (cherry q r) = lca t {cherrySecond q r} then 1 else 0) +
  (if lca t q.labels = lca t (cherry q r) ∨
      lca t q.labels = lca t {outgroup q r} then 1 else 0)

/-- All five clusters of an actual rooted binary tree on three named leaves. -/
def tinyClusters (r : Resolution) : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1, 2},
    match r with | .ab => {0, 1} | .ac => {0, 2} | .bc => {1, 2}}

def tinyRF (r s : Resolution) : ℕ :=
  ((tinyClusters r \ tinyClusters s) ∪ (tinyClusters s \ tinyClusters r)).card

/-- Unnormalised RF distance after restriction and unary suppression. -/
def rf (t : Tree) (q : Triple) (r : Resolution) : ℕ :=
  tinyRF r (induced t q)

structure Query where
  taxa : Triple
  resolution : Resolution
deriving DecidableEq

abbrev Profile := List Query

def complement : Profile → Profile
  | [] => []
  | q :: P =>
      { q with resolution := next q.resolution } ::
      { q with resolution := prev q.resolution } :: complement P

def usedTaxa : Profile → Finset ℕ
  | [] => ∅
  | q :: P => q.taxa.labels ∪ usedTaxa P

def Present (t : Tree) (P : Profile) : Prop :=
  ∀ q ∈ P, q.taxa.labels ⊆ leaves t

def Feasible (P : Profile) (t : Tree) : Prop :=
  WellFormed t ∧ leaves t = usedTaxa P

def agreement (t : Tree) : Profile → ℕ
  | [] => 0
  | q :: P => (if q.resolution = induced t q.taxa then 1 else 0) + agreement t P

def dupTotal (t : Tree) : Profile → ℕ
  | [] => 0
  | q :: P => dup t q.taxa q.resolution + dupTotal t P

def rfTotal (t : Tree) : Profile → ℕ
  | [] => 0
  | q :: P => rf t q.taxa q.resolution + rfTotal t P

def LcaTrichotomy (ab ac bc root : List Bool) : Prop :=
  (ab ≠ root ∧ ac = root ∧ bc = root) ∨
  (ac ≠ root ∧ ab = root ∧ bc = root) ∨
  (bc ≠ root ∧ ab = root ∧ ac = root)

end TripletMax
-- END SHARED DEFINITIONS
