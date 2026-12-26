import Mathlib

/-! The definitions shared by the independent challenge and the proof library.
Quartet profiles use the standard five-leaf local tree representation.  Its
15 codes are explicit; the local determinacy lemma is NOT an assumption.
No theorem, proof placeholder, or additional axiom occurs in this module. -/

namespace PairDisentangling

abbrev Split (α : Type*) := Finset (Finset α)
abbrev Profile (α : Type*) := Finset α → Split α

def splitMap {α β : Type*} (f : α ↪ β) (s : Split α) : Split β :=
  s.map ⟨Finset.map f, Finset.map_injective f⟩

def fiveSet {α : Type*} (f : Fin 5 ↪ α) (i : Fin 5) : Finset α :=
  (Finset.univ.erase i).map f

def otherFour : Fin 5 → Fin 4 → Fin 5 :=
  ![![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4],
    ![0, 1, 2, 4], ![0, 1, 2, 3]]

def fiveCode : Fin 15 → Fin 5 → Fin 3 :=
  ![![0,0,0,2,2], ![1,1,2,0,1], ![2,2,1,1,0],
    ![0,0,0,1,1], ![1,1,1,0,2], ![2,2,2,2,0],
    ![0,0,0,0,0], ![2,1,1,1,2], ![1,2,2,2,1],
    ![1,1,0,0,0], ![2,0,1,1,1], ![0,2,2,2,2],
    ![2,2,0,0,0], ![1,0,2,1,1], ![0,1,1,2,2]]

def fiveSplit (t : Fin 15) (i : Fin 5) : Split (Fin 5) :=
  let v := otherFour i
  if fiveCode t i = 0 then {{v 0, v 1}, {v 2, v 3}}
  else if fiveCode t i = 1 then {{v 0, v 2}, {v 1, v 3}}
  else {{v 0, v 3}, {v 1, v 2}}

/-- Every five-leaf restriction is one of the 15 binary five-leaf trees. -/
def LocalFive {α : Type*} (p : Profile α) : Prop :=
  ∀ f : Fin 5 ↪ α, ∃ t : Fin 15, ∀ i : Fin 5,
    p (fiveSet f i) = splitMap f (fiveSplit t i)

def leftEmbedding : Fin 5 ↪ Fin 7 :=
  ⟨![1, 2, 3, 0, 4], by decide⟩

def rightEmbedding : Fin 5 ↪ Fin 7 :=
  ⟨![4, 5, 6, 0, 1], by decide⟩

def anchorSet : Finset (Fin 7) := {0, 1, 2, 3}
def targetSet : Finset (Fin 7) := {0, 4, 5, 6}
def leftSet (i : Fin 4) : Finset (Fin 7) := fiveSet leftEmbedding i.castSucc
def rightSet (i : Fin 4) : Finset (Fin 7) := fiveSet rightEmbedding i.castSucc

/-- A three-link bridge; repeated final vertices require no extra query. -/
def bridge (i j : Fin 4) : Fin 4 → Finset (Fin 7) :=
  if i ≠ 3 then ![anchorSet, leftSet i, targetSet, targetSet]
  else if j ≠ 3 then ![anchorSet, rightSet j, targetSet, targetSet]
  else ![anchorSet, leftSet i, rightSet j, targetSet]

def joint {Q A : Type*} [DecidableEq A] (p₀ p₁ : Q → A) (q r : Q) : Finset (A × A) :=
  {(p₀ q, p₀ r), (p₁ q, p₁ r)}

noncomputable def transport {A : Type*} [DecidableEq A]
    (s : Finset (A × A)) (a : A) : A := by
  classical
  exact if h : ∃ b, (a, b) ∈ s then Classical.choose h else a

noncomputable def along {Q A : Type*} [DecidableEq A]
    (p₀ p₁ : Q → A) (v : Fin 4 → Q) (a : A) : A :=
  transport (joint p₀ p₁ (v 2) (v 3))
    (transport (joint p₀ p₁ (v 1) (v 2))
      (transport (joint p₀ p₁ (v 0) (v 1)) a))

/-- A bounded deterministic learner. Its output type can be a tree or hierarchy. -/
inductive Learner (Q A O : Type*) : ℕ → Type _
  | done (k : ℕ) (o : O) : Learner Q A O k
  | ask {k : ℕ} (q : Q) (next : A → Learner Q A O k) : Learner Q A O (k+1)

def run {Q A O : Type*} {k : ℕ} (L : Learner Q A O k) (p : Q → A) : O :=
  match L with
  | .done _ o => o
  | .ask q next => run (next (p q)) p

def detect {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) : O ⊕ Q :=
  match L with
  | .done _ o => .inl o
  | .ask q next => if p₀ q = p₁ q then detect (next (p₀ q)) p₀ p₁ else .inr q

def detectCost {Q A O : Type*} [DecidableEq A] {k : ℕ}
    (L : Learner Q A O k) (p₀ p₁ : Q → A) : ℕ :=
  match L with
  | .done _ _ => 0
  | .ask q next => if p₀ q = p₁ q then 1 + detectCost (next (p₀ q)) p₀ p₁ else 1

/-- Standard rooted binary hierarchy with an LCA operation characterized by
membership and minimality.  The split axiom is binary branching, not a
reconstruction or identifiability assumption. -/
structure Hierarchy (α : Type*) [Fintype α] [DecidableEq α] where
  clusters : Finset (Finset α)
  singleton_mem : ∀ a, {a} ∈ clusters
  empty_not_mem : ∅ ∉ clusters
  laminar : ∀ C ∈ clusters, ∀ D ∈ clusters,
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D
  lca : α → α → Finset α
  lca_mem : ∀ a b, lca a b ∈ clusters
  left_mem : ∀ a b, a ∈ lca a b
  right_mem : ∀ a b, b ∈ lca a b
  lca_min : ∀ a b C, C ∈ clusters → a ∈ C → b ∈ C → lca a b ⊆ C
  split : ∀ C ∈ clusters, 2 ≤ C.card → ∃ U ∈ clusters, ∃ V ∈ clusters,
    U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ U ∪ V = C

def rootedTriple {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) (a b c : α) : Prop := c ∉ H.lca a b

noncomputable def decodedClade {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → α → Prop) (a b : α) : Finset α := by
  classical
  exact Finset.univ.filter fun c => c = a ∨ c = b ∨ ¬ R a b c

noncomputable def decodedHierarchy {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → α → Prop) : Finset (Finset α) :=
  (Finset.univ.image fun a : α => ({a} : Finset α)) ∪
    (Finset.univ.filter fun p : α × α => p.1 ≠ p.2).image
      (fun p => decodedClade R p.1 p.2)

/-- Conservative oracle-call bound for the adaptive two-tree reduction. -/
def pairBudget (k : ℕ) : ℕ := 25 * k

/-! A concrete leaf-labelled binary tree and its ordinary clade semantics.
Children are ordered by their smallest label. Inserting taxa in increasing
order preserves this canonical orientation. -/

inductive NodeTree
  | leaf : ℕ → NodeTree
  | fork : NodeTree → NodeTree → NodeTree
  deriving DecidableEq

namespace NodeTree

def labels : NodeTree → Finset ℕ
  | .leaf a => {a}
  | .fork l r => labels l ∪ labels r

def clades : NodeTree → Finset (Finset ℕ)
  | .leaf a => {{a}}
  | .fork l r => insert (labels l ∪ labels r) (clades l ∪ clades r)

def repr : NodeTree → ℕ
  | .leaf a => a
  | .fork l _ => repr l

def Canonical : NodeTree → Prop
  | .leaf _ => True
  | .fork l r => Canonical l ∧ Canonical r ∧ repr l < repr r ∧ Disjoint (labels l) (labels r)

def Triple (t : NodeTree) (a b c : ℕ) : Prop :=
  ∃ C ∈ clades t, a ∈ C ∧ b ∈ C ∧ c ∉ C

inductive Direction | left | right | above
  deriving DecidableEq

noncomputable def answer (t : NodeTree) (a b z : ℕ) : Direction := by
  classical
  exact if Triple t a z b then .left else if Triple t b z a then .right else .above

def erase (z : ℕ) : NodeTree → Option NodeTree
  | .leaf a => if a = z then none else some (.leaf a)
  | .fork l r => match erase z l, erase z r with
    | none, none => none
    | some t, none => some t
    | none, some t => some t
    | some u, some v => some (.fork u v)

def insertLeaf (z : ℕ) (q : ℕ → ℕ → ℕ → Direction) : NodeTree → NodeTree
  | .leaf a => .fork (.leaf a) (.leaf z)
  | .fork l r => match q (repr l) (repr r) z with
    | .left => .fork (insertLeaf z q l) r
    | .right => .fork l (insertLeaf z q r)
    | .above => .fork (.fork l r) (.leaf z)

def leafCount : NodeTree → ℕ
  | .leaf _ => 1
  | .fork l r => leafCount l + leafCount r

def insertionCost (z : ℕ) (q : ℕ → ℕ → ℕ → Direction) : NodeTree → ℕ
  | .leaf _ => 0
  | .fork l r => match q (repr l) (repr r) z with
    | .left => 1 + insertionCost z q l
    | .right => 1 + insertionCost z q r
    | .above => 1

end NodeTree

end PairDisentangling
