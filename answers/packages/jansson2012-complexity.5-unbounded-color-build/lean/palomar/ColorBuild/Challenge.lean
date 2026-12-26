module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

open Finset

-- BEGIN SHARED DEFINITIONS
namespace ColorBuild

variable {α : Type*} [DecidableEq α]

/-- Aho-graph connectivity on the currently active leaf set. -/
inductive Connected (R : α → α → α → Prop) (U : Finset α) : α → α → Prop
  | refl {x} : x ∈ U → Connected R U x x
  | edge {x y z} : x ∈ U → y ∈ U → z ∈ U →
      (R x y z ∨ R y x z) → Connected R U x y
  | trans {x y z} : Connected R U x y → Connected R U y z → Connected R U x z

/-- A proper coloring of the quotient conflict graph, lifted to its leaves. -/
def ValidColoring (R : α → α → α → Prop) (U : Finset α) (c : α → ℕ) : Prop :=
  (∀ x y, Connected R U x y → c x = c y) ∧
  (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, R x y z →
    ¬Connected R U x z → c x ≠ c z)

/-- A coloring using the minimum possible number of colors. -/
def MinimumColoring (R : α → α → α → Prop) (U : Finset α) (c : α → ℕ) : Prop :=
  ValidColoring R U c ∧ ∀ d, ValidColoring R U d → (U.image c).card ≤ (U.image d).card

def HasTriplet (R : α → α → α → Prop) (U : Finset α) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, R x y z

/-- The exact internal-node count of a completed execution of coloring-augmented BUILD.
The terminal empty-triplet case returns a star, as ordinary BUILD does. Every nonterminal
call creates one root and recurses on every color class. All minimum-color choices are allowed. -/
inductive BuildCost (R : α → α → α → Prop) : Finset α → ℕ → Prop
  | leaf (U) : U.card ≤ 1 → BuildCost R U 0
  | star (U) : 2 ≤ U.card → ¬HasTriplet R U → BuildCost R U 1
  | branch (U) (c : α → ℕ) (cost : ℕ → ℕ) : HasTriplet R U →
      MinimumColoring R U c →
      (∀ q ∈ U.image c, BuildCost R (U.filter fun x => c x = q) (cost q)) →
      BuildCost R U (1 + ∑ q ∈ U.image c, cost q)

/-- Internal clades of a rooted phylogenetic tree. Singleton leaf clades are implicit.
The finite hierarchy representation permits arbitrary multifurcations. -/
def IsPhyloHierarchy (U : Finset α) (H : Finset (Finset α)) : Prop :=
  U ∈ H ∧ (∀ C ∈ H, C ⊆ U ∧ 2 ≤ C.card) ∧
  ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

/-- A rooted triplet is displayed precisely when a clade contains its paired leaves
and excludes its outgroup. -/
def Displays (H : Finset (Finset α)) (x y z : α) : Prop :=
  ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧ z ∉ C

def Consistent (R : α → α → α → Prop) (H : Finset (Finset α)) : Prop :=
  ∀ x y z, R x y z → Displays H x y z

/-- Two anchor leaves and p doubled cargo leaves for each owner. -/
abbrev Taxon (k p : ℕ) := Fin k × Option (Fin p) × Bool

def a {k p : ℕ} (i : Fin k) (b : Bool) : Taxon k p := (i, none, b)
def d {k p : ℕ} (i : Fin k) (j : Fin p) (b : Bool) : Taxon k p := (i, some j, b)

/-- The three explicitly given families of input triplets. -/
inductive Instance (k p : ℕ) : Taxon k p → Taxon k p → Taxon k p → Prop
  | anchor (i h : Fin k) : i ≠ h →
      Instance k p (a i false) (a i true) (a h false)
  | column (i : Fin k) (j l : Fin p) : j ≠ l →
      Instance k p (d i j false) (d i j true) (d i l false)
  | link (i h : Fin k) (j l : Fin p) (b e : Bool) : i ≠ h →
      (j, b) ≠ (l, e) → Instance k p (d i j b) (d i l e) (a h false)

def topKey {k p : ℕ} (x : Taxon k p) : Fin k × Bool := (x.1, x.2.1.isSome)

def lowerKey {k p : ℕ} (x : Taxon k p) : Bool ⊕ Fin p :=
  match x.2.1 with
  | none => Sum.inl x.2.2
  | some j => Sum.inr j

def ownerSet {k p : ℕ} (i : Fin k) : Finset (Taxon k p) :=
  univ.filter fun x => x.1 = i

def lowerColor {k p : ℕ} (x : Taxon k p) : ℕ :=
  match x.2.1 with
  | none => 0
  | some j => j.val

def anchorSet {k p : ℕ} (i : Fin k) : Finset (Taxon k p) :=
  {a i false, a i true}

def cargoSet (k p : ℕ) : Finset (Taxon k p) :=
  univ.filter fun x => x.2.1.isSome = true

def columnSet {k p : ℕ} (j : Fin p) : Finset (Taxon k p) :=
  univ.filter fun x => x.2.1 = some j

def competitor (k p : ℕ) : Finset (Finset (Taxon k p)) :=
  {univ, cargoSet k p} ∪ (univ.image fun i : Fin k => anchorSet (p := p) i) ∪
    (univ.image fun j : Fin p => columnSet (k := k) j)

end ColorBuild
-- END SHARED DEFINITIONS

namespace ColorBuildChallenge
open ColorBuild

theorem separation (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    Fintype.card (Taxon k p) = 2 * k * (p + 1) ∧
    BuildCost (Instance k p) univ (1 + k * (p + 1)) ∧
    (∀ n, BuildCost (Instance k p) univ n → n = 1 + k * (p + 1)) ∧
    IsPhyloHierarchy univ (competitor k p) ∧
    Consistent (Instance k p) (competitor k p) ∧
    (competitor k p).card ≤ k + p + 2 := by
  sorry

theorem unbounded_ratio (r : ℕ) :
    ∃ k p : ℕ, 2 ≤ k ∧ 2 ≤ p ∧
      IsPhyloHierarchy univ (competitor k p) ∧
      Consistent (Instance k p) (competitor k p) ∧
      BuildCost (Instance k p) univ (1 + k * (p + 1)) ∧
      ∀ n, BuildCost (Instance k p) univ n → r * (competitor k p).card < n := by
  sorry

end ColorBuildChallenge
