module

public import Init

@[expose] public section

/-!
Concrete binary reconciled gene trees and the original PLR formula.

Species vertices are root-to-vertex paths. A full binary species tree is
specified by its finite set of leaf paths. Gene-tree species maps are the
LCA maps induced by a fixed map from gene leaves to species leaves.
-/

namespace BinaryPLR

abbrev Path := List Bool

inductive Event where
  | duplication
  | speciation
  deriving DecidableEq

inductive Label where
  | duplication
  | speciation
  | extant
  deriving DecidableEq

/-- Every internal vertex has exactly two children. -/
inductive Tree where
  | leaf (gene : Nat)
  | fork (event : Event) (left right : Tree)
  deriving DecidableEq

def leafList : Tree → List Nat
  | .leaf g => [g]
  | .fork _ l r => leafList l ++ leafList r

def cluster (t : Tree) : List Nat := leafList t

def nodes : Tree → List Tree
  | .leaf g => [.leaf g]
  | .fork e l r => .fork e l r :: (nodes l ++ nodes r)

def label : Tree → Label
  | .leaf _ => .extant
  | .fork .duplication _ _ => .duplication
  | .fork .speciation _ _ => .speciation

def commonPrefix : Path → Path → Path
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => if a = b then a :: commonPrefix p q else []

/-- The species LCA map, computed from the descendant genes. -/
def species (σ : Nat → Path) : Tree → Path
  | .leaf g => σ g
  | .fork _ l r => commonPrefix (species σ l) (species σ r)

def pathPrefixes : Path → List Path
  | [] => [[]]
  | a :: p => [] :: (pathPrefixes p).map (a :: ·)

def speciesNodes (S : List Path) : List Path := S.flatMap pathPrefixes

/-- A nonempty, prefix-free collection of leaves of a full binary tree. -/
def ValidSpecies (S : List Path) : Prop :=
  S ≠ [] ∧ S.Nodup ∧
  (∀ a ∈ S, ∀ b ∈ S, a.IsPrefix b → a = b) ∧
  ∀ p ∈ speciesNodes S, p ∈ S ∨
    (p ++ [false] ∈ speciesNodes S ∧ p ++ [true] ∈ speciesNodes S)

instance (S : List Path) : Decidable (ValidSpecies S) := by
  unfold ValidSpecies
  infer_instance

def separates (p a b : Path) : Prop :=
  ((p ++ [false]).IsPrefix a ∧ (p ++ [true]).IsPrefix b) ∨
  ((p ++ [false]).IsPrefix b ∧ (p ++ [true]).IsPrefix a)

instance (p a b : Path) : Decidable (separates p a b) := by
  unfold separates
  infer_instance

/-- Exactly the leaf, ancestry and speciation constraints of PLR reconciliation.
Distinct gene identities are also checked recursively. -/
def Reconciled (S : List Path) (σ : Nat → Path) : Tree → Prop
  | .leaf g => σ g ∈ S
  | .fork e l r =>
      Reconciled S σ l ∧ Reconciled S σ r ∧
      (∀ g ∈ cluster l, g ∉ cluster r) ∧
      species σ (.fork e l r) ∈ speciesNodes S ∧
      (species σ (.fork e l r)).IsPrefix (species σ l) ∧
      (species σ (.fork e l r)).IsPrefix (species σ r) ∧
      (e = .speciation →
        separates (species σ (.fork e l r)) (species σ l) (species σ r))

def decReconciled (S : List Path) (σ : Nat → Path) (t : Tree) :
    Decidable (Reconciled S σ t) :=
  match t with
  | .leaf _ => by unfold Reconciled; infer_instance
  | .fork _ l r => by
      letI := decReconciled S σ l
      letI := decReconciled S σ r
      unfold Reconciled
      infer_instance

instance (S : List Path) (σ : Nat → Path) (t : Tree) :
    Decidable (Reconciled S σ t) := decReconciled S σ t

def CoversSpecies (S : List Path) (σ : Nat → Path) (t : Tree) : Prop :=
  (leafList t).map σ ⊆ S ∧ S ⊆ (leafList t).map σ

instance (S : List Path) (σ : Nat → Path) (t : Tree) :
    Decidable (CoversSpecies S σ t) := by
  unfold CoversSpecies
  infer_instance

/-- The computed species node is independently checked to be the LCA of
the species of every descendant gene. -/
def CorrectSpeciesMaps (S : List Path) (σ : Nat → Path) (t : Tree) : Prop :=
  ∀ u ∈ nodes t,
    species σ u ∈ speciesNodes S ∧
    (∀ g ∈ leafList u, (species σ u).IsPrefix (σ g)) ∧
    ∀ p ∈ speciesNodes S,
      (∀ g ∈ leafList u, p.IsPrefix (σ g)) → p.IsPrefix (species σ u)

instance (S : List Path) (σ : Nat → Path) (t : Tree) :
    Decidable (CorrectSpeciesMaps S σ t) := by
  unfold CorrectSpeciesMaps
  infer_instance

/-- Descend while one child still contains the whole queried clade. -/
def matchNode (q : List Nat) : Tree → Tree
  | .leaf g => .leaf g
  | .fork e l r =>
      if q ⊆ cluster l then matchNode q l
      else if q ⊆ cluster r then matchNode q r
      else .fork e l r

/-- Independent specification of the lowest common ancestor of a clade. -/
def IsLCA (q : List Nat) (t v : Tree) : Prop :=
  v ∈ nodes t ∧ q ⊆ cluster v ∧
  ∀ w ∈ nodes t, q ⊆ cluster w → cluster v ⊆ cluster w

instance (q : List Nat) (t v : Tree) : Decidable (IsLCA q t v) := by
  unfold IsLCA
  infer_instance

/-- Certifies every correspondence used to calculate one directed cost. -/
def CorrectMatches (a b : Tree) : Prop :=
  ∀ u ∈ nodes a, IsLCA (cluster u) b (matchNode (cluster u) b)

instance (a b : Tree) : Decidable (CorrectMatches a b) := by
  unfold CorrectMatches
  infer_instance

def pathDistance (a b : Path) : Nat :=
  a.length + b.length - 2 * (commonPrefix a b).length

def directedPath (σ : Nat → Path) (a b : Tree) : Nat :=
  ((nodes a).map fun u =>
    pathDistance (species σ u) (species σ (matchNode (cluster u) b))).foldl (· + ·) 0

def directedLabel (a b : Tree) : Nat :=
  ((nodes a).map fun u => if label u = label (matchNode (cluster u) b) then 0 else 1).foldl (· + ·) 0

def totalPath (σ : Nat → Path) (a b : Tree) : Nat :=
  directedPath σ a b + directedPath σ b a

def totalLabel (a b : Tree) : Nat := directedLabel a b + directedLabel b a

/-- A completely checked, common-leaf-set binary triple with all species represented. -/
def AdmissibleTriple (S : List Path) (σ : Nat → Path) (a b c : Tree) : Prop :=
  ValidSpecies S ∧
  Reconciled S σ a ∧ Reconciled S σ b ∧ Reconciled S σ c ∧
  CoversSpecies S σ a ∧ CoversSpecies S σ b ∧ CoversSpecies S σ c ∧
  CorrectSpeciesMaps S σ a ∧ CorrectSpeciesMaps S σ b ∧ CorrectSpeciesMaps S σ c ∧
  (cluster a ⊆ cluster b ∧ cluster b ⊆ cluster a) ∧
  (cluster b ⊆ cluster c ∧ cluster c ⊆ cluster b) ∧
  CorrectMatches a b ∧ CorrectMatches b a ∧
  CorrectMatches a c ∧ CorrectMatches c a ∧
  CorrectMatches b c ∧ CorrectMatches c b

instance (S : List Path) (σ : Nat → Path) (a b c : Tree) :
    Decidable (AdmissibleTriple S σ a b c) := by
  unfold AdmissibleTriple
  infer_instance

end BinaryPLR
