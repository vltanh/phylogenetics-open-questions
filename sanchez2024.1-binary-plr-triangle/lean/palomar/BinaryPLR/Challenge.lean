module

public import Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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

namespace BinaryPLR

open Tree Event

def dup := Tree.fork Event.duplication
def spec := Tree.fork Event.speciation

def a₁ := leaf 0
def b₁ := leaf 1
def a₂ := leaf 2
def b₂ := leaf 3
def c₁ := leaf 4

def balanced := dup (dup a₁ b₁) (dup a₂ b₂)
def comb := dup (dup (dup a₁ b₁) a₂) b₂

def labelSpecies : List Path := [[false], [true]]
def labelMap (g : Nat) : Path := if g = 0 ∨ g = 2 then [false] else [true]
def labelA := balanced
def labelB := comb
def labelC := dup (spec a₁ b₁) (spec a₂ b₂)

def pathSpecies : List Path := [[false, false], [false, true], [true]]
def pathMap (g : Nat) : Path :=
  if g = 4 then [true]
  else if g = 0 ∨ g = 2 then [false, false] else [false, true]
def pathA := dup comb c₁
def pathB := dup balanced c₁
def pathC := dup (dup a₁ b₁) (dup (dup a₂ b₂) c₁)

/-- The positive-distance label witness changes one label of the bridge. -/
def positiveLabelB := dup (dup (spec a₁ b₁) a₂) b₂

/-- Positive-distance path witnesses; all internal events are duplications. -/
def positivePathA := dup a₁ (dup b₁ (dup (dup a₂ b₂) c₁))
def positivePathB := dup a₁ (dup (dup b₁ (dup a₂ b₂)) c₁)
def positivePathC := dup a₁ (dup (dup (dup b₁ b₂) a₂) c₁)

def shiftGenes (k : Nat) : Tree → Tree
  | .leaf g => .leaf (k + g)
  | .fork e l r => .fork e (shiftGenes k l) (shiftGenes k r)

/-- A single fixed witness for every convex or nonzero nonnegative weighting. -/
def uniformSpecies : List Path :=
  [[false, false], [false, true], [true, false, false], [true, false, true], [true, true]]
def uniformMap (g : Nat) : Path :=
  if g < 4 then false :: labelMap g else true :: pathMap (g - 4)
def uniformA := spec labelA (shiftGenes 4 positivePathA)
def uniformB := spec positiveLabelB (shiftGenes 4 positivePathB)
def uniformC := spec labelC (shiftGenes 4 positivePathC)

/-- Five-gene witness for every weight, allowing one zero distance at α = 0. -/
def compactA := positivePathA
def compactB := positivePathB
def compactC := dup a₁ (spec (dup (dup b₁ b₂) a₂) c₁)

end BinaryPLR

namespace BinaryPLR

variable {R : Type*} [AddCommMonoid R]

/-- Natural coefficients implemented by repeated addition. -/
def repeatAdd : Nat → R → R
  | 0, _ => 0
  | n + 1, x => repeatAdd n x + x

/-- The same linear combination as PLR, with arbitrary independent weights.
For real weights it is `u * totalPath + v * totalLabel`. -/
def weighted (u v : R) (σ : Nat → Path) (a b : Tree) : R :=
  repeatAdd (totalPath σ a b) u + repeatAdd (totalLabel a b) v

end BinaryPLR

namespace BinaryPLR

def plr (α : ℝ) (σ : Nat → Path) (a b : Tree) : ℝ := weighted α (1 - α) σ a b

end BinaryPLR
-- END SHARED DEFINITIONS

namespace BinaryPLRChallenge

open BinaryPLR
variable {R : Type*} [AddCommMonoid R]

theorem uniform_weighted_margin (u v : R) :
    weighted u v uniformMap uniformA uniformC =
      weighted u v uniformMap uniformA uniformB +
      weighted u v uniformMap uniformB uniformC + (u + v) := by
  sorry

section Order
variable [PartialOrder R] [AddLeftMono R] [AddLeftStrictMono R]

theorem fixed_binary_triangle_failure (u v : R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    AdmissibleTriple uniformSpecies uniformMap uniformA uniformB uniformC ∧
    (leafList uniformA).length = 9 ∧ uniformSpecies.length = 5 ∧
    0 < weighted u v uniformMap uniformA uniformB ∧
    0 < weighted u v uniformMap uniformB uniformC ∧
    0 < weighted u v uniformMap uniformA uniformC ∧
    weighted u v uniformMap uniformA uniformB +
      weighted u v uniformMap uniformB uniformC <
      weighted u v uniformMap uniformA uniformC := by
  sorry

theorem label_zero_distance_obstruction (u v : R) (hv : 0 < v) :
    AdmissibleTriple labelSpecies labelMap labelA labelB labelC ∧
    weighted u v labelMap labelA labelB = 0 ∧
    weighted u v labelMap labelB labelC < weighted u v labelMap labelA labelC := by
  sorry

theorem path_zero_distance_obstruction (u v : R) (hu : 0 < u) :
    AdmissibleTriple pathSpecies pathMap pathA pathB pathC ∧
    weighted u v pathMap pathA pathB = 0 ∧
    weighted u v pathMap pathB pathC < weighted u v pathMap pathA pathC := by
  sorry

theorem no_distance_preserving_quotient (u v : R) (h : 0 < u + v)
    (X : Type*) (d : X → X → R) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (f : Tree → X)
    (hab : d (f uniformA) (f uniformB) = weighted u v uniformMap uniformA uniformB)
    (hbc : d (f uniformB) (f uniformC) = weighted u v uniformMap uniformB uniformC)
    (hac : d (f uniformA) (f uniformC) = weighted u v uniformMap uniformA uniformC) : False := by
  sorry

end Order

/-- One fixed five-gene, three-species triple for every original PLR weight. -/
theorem compact_binary_plr_failure (α : ℝ) :
    AdmissibleTriple pathSpecies pathMap compactA compactB compactC ∧
    (leafList compactA).length = 5 ∧ pathSpecies.length = 3 ∧
    plr α pathMap compactA compactC =
      plr α pathMap compactA compactB + plr α pathMap compactB compactC + 1 := by
  sorry

theorem compact_plr_positive (α : ℝ) (hlo : 0 < α) (hhi : α ≤ 1) :
    0 < plr α pathMap compactA compactB ∧
    0 < plr α pathMap compactB compactC ∧
    0 < plr α pathMap compactA compactC := by
  sorry

/-- A fixed triple with all pairwise distances positive for every allowed weight. -/
theorem fixed_binary_plr_failure (α : ℝ) (hlo : 0 ≤ α) (hhi : α ≤ 1) :
    AdmissibleTriple uniformSpecies uniformMap uniformA uniformB uniformC ∧
    (leafList uniformA).length = 9 ∧ uniformSpecies.length = 5 ∧
    0 < plr α uniformMap uniformA uniformB ∧
    0 < plr α uniformMap uniformB uniformC ∧
    0 < plr α uniformMap uniformA uniformC ∧
    plr α uniformMap uniformA uniformC =
      plr α uniformMap uniformA uniformB + plr α uniformMap uniformB uniformC + 1 := by
  sorry

end BinaryPLRChallenge
