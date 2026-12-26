import Mathlib

/-!
Canonical definitions for the missing-data separator construction.
The Challenge copies this block verbatim and imports only Mathlib.
No result about separators or perfect phylogenies is assumed here.
-/

-- BEGIN SHARED DEFINITIONS
namespace MissingSeparators

inductive Core (q : ℕ) where
  | source : Core q
  | sink : Core q
  | left : Fin q → Core q
  | right : Fin q → Core q
  deriving DecidableEq, Fintype

inductive Phase where
  | first | middle | last
  deriving DecidableEq, Fintype

abbrev Character (q r : ℕ) := Core q ⊕ Fin r
abbrev Taxon (q r : ℕ) := (Fin q × Phase) ⊕ Fin (r + 1)
abbrev Vertex (q r : ℕ) := Character q r × Bool

def edgeStart {q : ℕ} (e : Fin q × Phase) : Core q :=
  match e.2 with
  | .first => .source
  | .middle => .left e.1
  | .last => .right e.1

def edgeEnd {q : ℕ} (e : Fin q × Phase) : Core q :=
  match e.2 with
  | .first => .left e.1
  | .middle => .right e.1
  | .last => .sink

/-- A binary partial character matrix; `none` is a missing observation. -/
def matrix (q r : ℕ) : Taxon q r → Character q r → Option Bool
  | .inl e, .inl c =>
      if c = edgeStart e ∨ c = edgeEnd e then some true else none
  | .inl _, .inr _ => some false
  | .inr _, .inl _ => some false
  | .inr z, .inr j => if j.val < z.val then some true else some false

/-- The proposed completion changes every missing core entry to one. -/
def completed (q r : ℕ) : Taxon q r → Character q r → Bool
  | .inl _, .inl _ => true
  | .inl _, .inr _ => false
  | .inr _, .inl _ => false
  | .inr z, .inr j => decide (j.val < z.val)

/-- The literal partition-intersection adjacency of a partial binary matrix. -/
def PIAdj {X C : Type*} (M : X → C → Option Bool) (u v : C × Bool) : Prop :=
  u.1 ≠ v.1 ∧ ∃ x, M x u.1 = some u.2 ∧ M x v.1 = some v.2

def coreVertex {q r : ℕ} (c : Core q) : Vertex q r := (.inl c, true)
def markerZero {q r : ℕ} (j : Fin r) : Vertex q r := (.inr j, false)

/-- A walk in the graph induced by the vertices outside `S`. -/
inductive AvoidWalk {V : Type*} (R : V → V → Prop) (S : Finset V) : V → V → Prop
  | refl (v : V) (hv : v ∉ S) : AvoidWalk R S v v
  | append {u v w : V} :
      AvoidWalk R S u v → R v w → w ∉ S → AvoidWalk R S u w

def Separates (q r : ℕ) (S : Finset (Vertex q r)) : Prop :=
  coreVertex Core.source ∉ S ∧ coreVertex Core.sink ∉ S ∧
    ¬AvoidWalk (PIAdj (matrix q r)) S (coreVertex Core.source) (coreVertex Core.sink)

/-- Inclusion-minimal separation of the two specified, undeleted terminals. -/
def MinimalST (q r : ℕ) (S : Finset (Vertex q r)) : Prop :=
  Separates q r S ∧
    ∀ T : Finset (Vertex q r), T ⊆ S → Separates q r T → T = S

/-- At most one state of any character occurs in a legal separator. -/
def Legal {q r : ℕ} (S : Finset (Vertex q r)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v

def chooseVertex {q r : ℕ} (σ : Fin q → Bool) (i : Fin q) : Vertex q r :=
  if σ i = true then coreVertex (.right i) else coreVertex (.left i)

def choiceSet {q r : ℕ} (σ : Fin q → Bool) : Finset (Vertex q r) :=
  Finset.univ.image markerZero ∪ Finset.univ.image (chooseVertex σ)

def choiceFamily (q r : ℕ) : Finset (Finset (Vertex q r)) :=
  Finset.univ.image (choiceSet (r := r))

def missingRow (q r : ℕ) (x : Taxon q r) : Finset (Character q r) :=
  Finset.univ.filter (fun c => matrix q r x c = none)

def missingColumn (q r : ℕ) (c : Character q r) : Finset (Taxon q r) :=
  Finset.univ.filter (fun x => matrix q r x c = none)

def missingTotal (q r : ℕ) : ℕ :=
  ∑ x : Taxon q r, (missingRow q r x).card

def Completes {X C : Type*} (M : X → C → Option Bool) (F : X → C → Bool) : Prop :=
  ∀ x c b, M x c = some b → F x c = b

/-- Concrete finite rooted-tree vertices: root, core-clade vertex, marker chain, taxa. -/
inductive TreeNode (q r : ℕ) where
  | root : TreeNode q r
  | core : TreeNode q r
  | marker : Fin r → TreeNode q r
  | leaf : Taxon q r → TreeNode q r
  deriving DecidableEq, Fintype

def parent {q r : ℕ} : TreeNode q r → TreeNode q r
  | .root => .root
  | .core => .root
  | .marker j => if h : j.val = 0 then .root
      else .marker ⟨j.val - 1, by omega⟩
  | .leaf (.inl _) => .core
  | .leaf (.inr z) => if h : z.val = 0 then .root
      else .marker ⟨z.val - 1, by omega⟩

def depth {q r : ℕ} : TreeNode q r → ℕ
  | .root => 0
  | .core => 1
  | .marker j => j.val + 1
  | .leaf (.inl _) => 2
  | .leaf (.inr z) => z.val + 1

def nodeState {q r : ℕ} : TreeNode q r → Character q r → Bool
  | .root, _ => false
  | .core, .inl _ => true
  | .core, .inr _ => false
  | .marker _, .inl _ => false
  | .marker k, .inr j => decide (j.val ≤ k.val)
  | .leaf x, c => completed q r x c

def mutation {q r : ℕ} : Character q r → TreeNode q r
  | .inl _ => .core
  | .inr j => .marker j

/-- An explicit parent-tree perfect phylogeny with one change per binary character.

Strict depth descent gives an acyclic connected parent tree.  Taxa are its leaves.
The unique-change identity records the actual edge on which each character changes.
-/
def TreeRealizes (q r : ℕ) : Prop :=
  parent (TreeNode.root : TreeNode q r) = .root ∧
  (∀ v : TreeNode q r, v ≠ .root → depth (parent v) < depth v) ∧
  (∀ v : TreeNode q r, ∀ x : Taxon q r, parent v ≠ .leaf x) ∧
  (∀ v : TreeNode q r, (∀ x : Taxon q r, v ≠ .leaf x) →
    ∃ w : TreeNode q r, w ≠ v ∧ parent w = v) ∧
  (∀ c : Character q r, nodeState (.root : TreeNode q r) c = false) ∧
  (∀ x c, nodeState (TreeNode.leaf x) c = completed q r x c) ∧
  (∀ v : TreeNode q r, ∀ c : Character q r,
    nodeState v c ≠ nodeState (parent v) c ↔ v = mutation c)

end MissingSeparators
-- END SHARED DEFINITIONS
