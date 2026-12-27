module

public import Mathlib

/-! An agreement tree is a topological restriction of a switching of each
rooted level-one network. The label type is Fin n and each input uses all labels.
Full and trimmed states give a common-leaf support for the dynamic program.
The sparse transcript models stored rows and charges their sizes, dependencies
and reversed arcs. The height bound counts directed path edges. -/

open scoped BigOperators

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace SparseMasn

/-- A path specifies its subsequent vertices, excluding the start. -/
def Follows {V : Type} (edge : V → V → Prop) (start : V) : List V → Prop
  | [] => True
  | next :: tail => edge start next ∧ Follows edge next tail

def Reaches {V : Type} (edge : V → V → Prop) (u v : V) : Prop :=
  u = v ∨ ∃ middle, Follows edge u (middle ++ [v])

structure Network (labels vertices : ℕ) where
  root : Fin vertices
  children : Fin vertices → List (Fin vertices)
  label : Fin vertices → Option (Fin labels)

variable {n v w : ℕ}

def Network.Edge (N : Network n v) (a b : Fin v) : Prop :=
  b ∈ N.children a

def Network.undirected (N : Network n v) (a b : Fin v) : Prop :=
  N.Edge a b ∨ N.Edge b a

def Network.parents (N : Network n v) (u : Fin v) : Finset (Fin v) :=
  Finset.univ.filter (fun a => u ∈ N.children a)

def Network.Hybrid (N : Network n v) (u : Fin v) : Prop :=
  (N.parents u).card = 2

def Network.Valid (N : Network n v) : Prop :=
  (∀ u, (N.children u).Nodup ∧ (N.children u).length ≤ 2) ∧
  (∀ u, ¬ ∃ middle, Follows N.Edge u (middle ++ [u])) ∧
  (∀ u, Reaches N.Edge N.root u) ∧
  (N.parents N.root).card = 0 ∧
  (∀ u, u ≠ N.root →
    ((N.parents u).card = 1 ∨ (N.parents u).card = 2) ∧
    ¬ ((N.parents u).card = 1 ∧ (N.children u).length = 1)) ∧
  (∀ u, (N.label u).isSome = true ↔ N.children u = []) ∧
  ∀ a, ∃! u, N.label u = some a

/-- Every undirected simple cycle contains at most one reticulation. -/
def Network.LevelOne (N : Network n v) : Prop :=
  ∀ (first : Fin v) (tail : List (Fin v)),
    3 ≤ (first :: tail).length →
    (first :: tail).Nodup →
    Follows N.undirected first (tail ++ [first]) →
    ∀ a ∈ first :: tail, ∀ b ∈ first :: tail, N.Hybrid a → N.Hybrid b → a = b

/-- Trim target h for a proper arm vertex u of a gall with split s. -/
def Network.ArmTarget (N : Network n v) (u h : Fin v) : Prop :=
  N.Hybrid h ∧ ∃ (s : Fin v) (firstArm secondArm : List (Fin v)),
    Follows N.Edge s (firstArm ++ [h]) ∧
    Follows N.Edge s (secondArm ++ [h]) ∧
    firstArm ≠ secondArm ∧
    (∀ a ∈ firstArm, a ∉ secondArm) ∧
    (u ∈ firstArm ∨ u ∈ secondArm)

def Network.HeightAtMost (N : Network n v) (h : ℕ) : Prop :=
  ∀ (path : List (Fin v)), Follows N.Edge N.root path → path.length ≤ h

inductive Tree (labels : ℕ)
  | empty
  | leaf (label : Fin labels)
  | join (left right : Tree labels)
deriving DecidableEq

def Tree.leafCount : Tree n → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .join left right => left.leafCount + right.leafCount

def Tree.combine (left right : Tree n) : Tree n :=
  match left, right with
  | .empty, other => other
  | other, .empty => other
  | left, right => .join left right

inductive SameTree : Tree n → Tree n → Prop
  | empty : SameTree .empty .empty
  | leaf (a : Fin n) : SameTree (.leaf a) (.leaf a)
  | join {a b c d : Tree n} : SameTree a c → SameTree b d →
      SameTree (.join a b) (.join c d)
  | swapped {a b c d : Tree n} : SameTree a d → SameTree b c →
      SameTree (.join a b) (.join c d)

def Network.Choice (N : Network n v) (parent : Fin v → Fin v) : Prop :=
  ∀ a, a ≠ N.root → N.Edge (parent a) a

/-- Keep a chosen parent at each nonroot vertex and a chosen set of labels.
Trimmed states remove the designated descendant hybrid and its downstream routes. -/
def Network.switched (N : Network n v) (parent : Fin v → Fin v)
    (kept : Finset (Fin n)) (trim : Option (Fin v)) : ℕ → Fin v → Tree n
  | 0, _ => .empty
  | fuel + 1, a =>
    if some a = trim then .empty else
    match N.label a with
    | some label => if label ∈ kept then .leaf label else .empty
    | none =>
      ((N.children a).filter (fun child => parent child == a)).foldl
        (fun result child => result.combine (N.switched parent kept trim fuel child)) .empty

def Network.Displays (N : Network n v) (u : Fin v) (trim : Option (Fin v))
    (tree : Tree n) : Prop :=
  ∃ parent, N.Choice parent ∧ ∃ kept, SameTree tree (N.switched parent kept trim v u)

abbrev State (vertices : ℕ) := Fin vertices × Bool

structure Grammar (labels vertices : ℕ) where
  literal : State vertices → Option (Fin labels)
  descend : State vertices → List (State vertices)
  join : State vertices → List (State vertices × State vertices)

def Grammar.Edge (G : Grammar n v) (a b : State v) : Prop :=
  b ∈ G.descend a

def Grammar.ReachesLabel (G : Grammar n v) (s : State v) (a : Fin n) : Prop :=
  ∃ t, Reaches G.Edge s t ∧ G.literal t = some a

inductive Accepts (G : Grammar n v) : State v → Tree n → Prop
  | empty (s : State v) : Accepts G s .empty
  | literal {s : State v} {a : Fin n} :
      G.literal s = some a → Accepts G s (.leaf a)
  | descend {s t : State v} {tree : Tree n} :
      G.Edge s t → Accepts G t tree → Accepts G s tree
  | join {s a b : State v} {left right : Tree n} :
      (a, b) ∈ G.join s → left ≠ .empty → right ≠ .empty →
      Accepts G a left → Accepts G b right → Accepts G s (.join left right)
  | swapped {s a b : State v} {left right : Tree n} :
      (a, b) ∈ G.join s → left ≠ .empty → right ≠ .empty →
      Accepts G b left → Accepts G a right → Accepts G s (.join left right)

/-- False is full. True is trimmed, or empty when no trim can occur. -/
def Grammar.Represents (G : Grammar n v) (N : Network n v) : Prop :=
  (∀ u tree, Accepts G (u, false) tree ↔ N.Displays u none tree) ∧
  (∀ u h, N.ArmTarget u h → ∀ tree,
    Accepts G (u, true) tree ↔ N.Displays u (some h) tree) ∧
  (∀ u, (¬ ∃ h, N.ArmTarget u h) →
    ∀ tree, Accepts G (u, true) tree ↔ tree = .empty) ∧
  (∀ a b, G.Edge a b → N.Edge a.1 b.1) ∧
  ∀ u a b, (a, b) ∈ G.join u → G.Edge u a ∧ G.Edge u b

def CommonLabel (G : Grammar n v) (H : Grammar n w) (u : State v) (z : State w) : Prop :=
  ∃ a, G.ReachesLabel u a ∧ H.ReachesLabel z a

noncomputable def supportSize (G : Grammar n v) (H : Grammar n w) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : State v × State w => CommonLabel G H p.1 p.2)).card

def Optimal (G : Grammar n v) (H : Grammar n w)
    (u : State v) (z : State w) (tree : Tree n) : Prop :=
  Accepts G u tree ∧ Accepts H z tree ∧
  ∀ other, Accepts G u other → Accepts H z other → other.leafCount ≤ tree.leafCount

def recurrence (G : Grammar n v) (H : Grammar n w)
    (s : State v → State w → ℕ) (u : State v) (z : State w) : ℕ :=
  let literal := match G.literal u, H.literal z with
    | some a, some b => if a = b then 1 else 0
    | _, _ => 0
  let diagonal := (G.descend u).map (fun a => s a z) ++
    (H.descend z).map (fun b => s u b)
  let joins := (G.join u).flatMap (fun a => (H.join z).flatMap (fun b => [
    s a.1 b.1 + s a.2 b.2, s a.1 b.2 + s a.2 b.1]))
  (diagonal ++ joins).foldl max literal

/-- A sparse transcript, with zero inferred for cells absent from its visited row. -/
structure SparseRows (labels left right : ℕ) where
  row : State left → List (State right)
  value : State left → State right → ℕ

def SparseRows.Correct (G : Grammar n v) (H : Grammar n w) (P : SparseRows n v w) : Prop :=
  (∀ u, (P.row u).Nodup) ∧
  (∀ u z, z ∈ P.row u ↔ CommonLabel G H u z) ∧
  (∀ u z, z ∉ P.row u → P.value u z = 0) ∧
  ∀ u z, z ∈ P.row u → P.value u z = recurrence G H P.value u z

/-- Charges for input descriptors, supported cell visits, child-row loading and reverse arcs.
The fixed local recurrence options per visit and fixed words per charge appear in the bound's
constant. -/
def SparseRows.charges (G : Grammar n v) (H : Grammar n w) (P : SparseRows n v w) : ℕ :=
  v + w + ∑ u : State v,
    ((P.row u).length + ((G.descend u).map (fun child => (P.row child).length)).sum +
    ((P.row u).map (fun z =>
      (Finset.univ.filter (fun parent : State w => z ∈ H.descend parent)).card)).sum)

def SparseRows.storage (P : SparseRows n v w) : ℕ :=
  v + w + ∑ u : State v, (P.row u).length

end SparseMasn
-- END SHARED DEFINITIONS

namespace SparseMasnChallenge

open SparseMasn

/-- State construction for valid level-one networks in Section 2. -/
theorem grammar_exists {n v : ℕ} (N : Network n v)
    (valid : N.Valid) (level : N.LevelOne) :
    ∃ G : Grammar n v, G.Represents N := by
  sorry

/-- Lemma 1. The recurrence returns the optimum and characterizes positive entries. -/
theorem recurrence_exact {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (levelN : N.LevelOne) (levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (score : State v → State w → ℕ)
    (fixed : ∀ u z, score u z = recurrence G H score u z) :
    ∀ u z, (∃ tree, Optimal G H u z tree ∧ score u z = tree.leafCount) ∧
      (0 < score u z ↔ CommonLabel G H u z) := by
  sorry

/-- Theorem 1. Sparse evaluation, optimal agreement witness and uniform operation charge. -/
theorem sparse_evaluation :
    ∃ C : ℕ, ∀ {n v w : ℕ} (N : Network n v) (M : Network n w),
      N.Valid → M.Valid → N.LevelOne → M.LevelOne →
      ∃ (G : Grammar n v) (H : Grammar n w) (P : SparseRows n v w) (tree : Tree n),
        G.Represents N ∧ H.Represents M ∧ P.Correct G H ∧
        Optimal G H (N.root, false) (M.root, false) tree ∧
        P.value (N.root, false) (M.root, false) = tree.leafCount ∧
        P.charges G H ≤ C * (n + supportSize G H) ∧
        P.storage ≤ C * (n + supportSize G H) := by
  sorry

/-- Theorem 1. The support bound at given longest root-to-leaf path lengths. -/
theorem height_bound {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (levelN : N.LevelOne) (levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (h₁ h₂ : ℕ) (shortN : N.HeightAtMost h₁) (shortM : M.HeightAtMost h₂) :
    supportSize G H ≤ 16 * n * (h₁ + 1) * (h₂ + 1) := by
  sorry

end SparseMasnChallenge
