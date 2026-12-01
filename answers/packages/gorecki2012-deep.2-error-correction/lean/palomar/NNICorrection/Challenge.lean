module
public import Mathlib

@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace NNICorrection
open scoped BigOperators

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

namespace Tree

variable {α : Type*} [DecidableEq α]

def leaves : Tree α → Finset α
  | .leaf a => {a}
  | .node l r => leaves l ∪ leaves r

def leafList : Tree α → List α
  | .leaf a => [a]
  | .node l r => leafList l ++ leafList r

def leafCount : Tree α → ℕ
  | .leaf _ => 1
  | .node l r => leafCount l + leafCount r

/-- A local joining cost. No separability or optimality assumptions are imposed. -/
abbrev LocalCost (α : Type*) := Finset α → Finset α → ℤ

def cost (φ : LocalCost α) : Tree α → ℤ
  | .leaf _ => 0
  | .node l r => cost φ l + cost φ r + φ (leaves l) (leaves r)

/-- Root on the attachment edge of X to Y, or on an edge inside X. -/
def armRoots : Tree α → Tree α → List (Tree α)
  | .leaf a, y => [.node (.leaf a) y]
  | .node a b, y => .node (.node a b) y ::
      (armRoots a (.node b y) ++ armRoots b (.node a y))

/-- All root edges of the unrooted tree represented by the displayed root edge. -/
def edgeRoots (a b : Tree α) : List (Tree α) :=
  .node a b :: ((armRoots a b).tail ++ (armRoots b a).tail)

/-- A recursive, attained minimum over the actual `armRoots` list. -/
def armMin (φ : LocalCost α) : Tree α → Tree α → ℤ
  | .leaf a, y => cost φ (.node (.leaf a) y)
  | .node a b, y => min (cost φ (.node (.node a b) y))
      (min (armMin φ a (.node b y)) (armMin φ b (.node a y)))

def min5 (a b c d e : ℤ) : ℤ := min a (min b (min c (min d e)))

def fourMin (φ : LocalCost α) (a b c d : Tree α) : ℤ :=
  min5 (cost φ (.node (.node a b) (.node c d)))
    (armMin φ a (.node b (.node c d)))
    (armMin φ b (.node a (.node c d)))
    (armMin φ c (.node d (.node a b)))
    (armMin φ d (.node c (.node a b)))

/-- Shift an already-computed arm optimum when its exterior changes. -/
def shifted (φ : LocalCost α) (arm oldOutside newOutside : Tree α) : ℤ :=
  armMin φ arm oldOutside + cost φ newOutside - cost φ oldOutside

/-- Five-way oracle for the NNI AB|CD -> AC|BD. All minima use the OLD tree. -/
def nniOracle (φ : LocalCost α) (a b c d : Tree α) : ℤ :=
  min5 (cost φ (.node (.node a c) (.node b d)))
    (shifted φ a (.node b (.node c d)) (.node c (.node b d)))
    (shifted φ c (.node d (.node a b)) (.node a (.node b d)))
    (shifted φ b (.node a (.node c d)) (.node d (.node a c)))
    (shifted φ d (.node c (.node a b)) (.node b (.node a c)))

/-- LCA node address in the supplied species tree; left = false, right = true.
On nonempty covered sets and distinct species labels this is the ordinary LCA.
-/
def lcaPath : Tree α → Finset α → List Bool
  | .leaf _, _ => []
  | .node l r, x =>
      if x ⊆ leaves l then false :: lcaPath l x
      else if x ⊆ leaves r then true :: lcaPath r x
      else []

def commonPrefix : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: p, b :: q => if a = b then a :: commonPrefix p q else []

/-- Integer weight of a root path, using its actual directed edge addresses. -/
def pathWeight (w : List Bool → ℤ) (p : List Bool) : ℤ :=
  ∑ i ∈ Finset.range p.length, w (p.take (i + 1))

def pathDistance (w : List Bool → ℤ) (p q : List Bool) : ℤ :=
  pathWeight w p + pathWeight w q - 2 * pathWeight w (commonPrefix p q)

def speciesPairCost (s : Tree α) (w : List Bool → ℤ) : LocalCost α :=
  fun x y => pathDistance w (lcaPath s x) (lcaPath s y)

def rawDC (s g : Tree α) : ℤ := cost (speciesPairCost s (fun _ => 1)) g

/-- Weighted edges in the minimal species subtree joining the sampled labels. -/
def sampledEdges (s : Tree α) (x : Finset α) : Finset (List Bool) :=
  x.biUnion fun a =>
    let p := lcaPath s {a}
    ((Finset.range p.length).image fun i => p.take (i + 1)).filter
      fun e => (lcaPath s x).length < e.length

def sampleOffset (s : Tree α) (w : List Bool → ℤ) (x : Finset α) : ℤ :=
  ∑ e ∈ sampledEdges s x, w e

def normalizedCost (φ : LocalCost α) (offset : Finset α → ℤ) (g : Tree α) : ℤ :=
  cost φ g - offset (leaves g)

/-- The allowed candidate set and move penalties are explicit inputs. -/
def PenalizedWinner {ι : Type*} (allowed : Finset ι) (value penalty : ι → ℤ)
    (i : ι) : Prop :=
  i ∈ allowed ∧ ∀ j ∈ allowed, value i + penalty i ≤ value j + penalty j

end Tree
end NNICorrection
-- END SHARED DEFINITIONS

namespace NNICorrectionChallenge
open NNICorrection NNICorrection.Tree
variable {α : Type*} [DecidableEq α]

theorem arm_minimum (φ : LocalCost α) (x y : NNICorrection.Tree α) :
    ∃ r ∈ armRoots x y, cost φ r = armMin φ x y ∧
      ∀ t ∈ armRoots x y, armMin φ x y ≤ cost φ t := by
  sorry

theorem armRoots_length (x y : NNICorrection.Tree α) :
    (armRoots x y).length + 1 = 2 * leafCount x := by
  sorry

theorem edgeRoots_length (a b : NNICorrection.Tree α) :
    (edgeRoots a b).length + 3 = 2 * (leafCount a + leafCount b) := by
  sorry

theorem armMin_exterior (φ : LocalCost α) (x y z : NNICorrection.Tree α)
    (h : leaves z = leaves y) :
    armMin φ x z = armMin φ x y + (cost φ z - cost φ y) := by
  sorry

theorem mem_four_roots (a b c d r : NNICorrection.Tree α) :
    r ∈ edgeRoots (.node a b) (.node c d) ↔
      r = .node (.node a b) (.node c d) ∨
      r ∈ armRoots a (.node b (.node c d)) ∨
      r ∈ armRoots b (.node a (.node c d)) ∨
      r ∈ armRoots c (.node d (.node a b)) ∨
      r ∈ armRoots d (.node c (.node a b)) := by
  sorry

theorem four_minimum (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    ∃ r ∈ edgeRoots (.node a b) (.node c d),
      cost φ r = fourMin φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a b) (.node c d), fourMin φ a b c d ≤ cost φ t := by
  sorry

theorem nniOracle_eq_fourMin (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    nniOracle φ a b c d = fourMin φ a c b d := by
  sorry

theorem nni_optimal (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      cost φ r = nniOracle φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), nniOracle φ a b c d ≤ cost φ t := by
  sorry

theorem species_nni_optimal (s : NNICorrection.Tree α) (w : List Bool → ℤ)
    (a b c d : NNICorrection.Tree α) :
    let φ := speciesPairCost s w
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      cost φ r = nniOracle φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), nniOracle φ a b c d ≤ cost φ t := by
  sorry

theorem normalized_nni_optimal (φ : LocalCost α) (offset : Finset α → ℤ)
    (a b c d : NNICorrection.Tree α) :
    let v := nniOracle φ a b c d - offset (leaves (.node (.node a c) (.node b d)))
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      normalizedCost φ offset r = v ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), v ≤ normalizedCost φ offset t := by
  sorry

theorem penalized_selection {ι : Type*} [DecidableEq ι]
    (allowed : Finset ι) (roots : ι → List (NNICorrection.Tree α)) (φ : LocalCost α)
    (value penalty : ι → ℤ) (i : ι)
    (hwin : PenalizedWinner allowed value penalty i)
    (hvalues : ∀ j ∈ allowed, ∃ r ∈ roots j,
      cost φ r = value j ∧ ∀ t ∈ roots j, value j ≤ cost φ t) :
    ∃ r ∈ roots i, cost φ r = value i ∧
      ∀ j ∈ allowed, ∀ t ∈ roots j, cost φ r + penalty i ≤ cost φ t + penalty j := by
  sorry

end NNICorrectionChallenge
