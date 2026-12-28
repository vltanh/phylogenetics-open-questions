module
public import Mathlib

@[expose] public section

namespace VisibleObstruction
open scoped symmDiff

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
abbrev Clades (l : ℕ) := Finset (Finset (Fin l))
abbrev Switch (k : ℕ) := Fin k → Bool

def Arc {n : ℕ} (E : Edges n) (u v : Fin n) : Prop := (u,v) ∈ E

instance {n : ℕ} (E : Edges n) (u v : Fin n) : Decidable (Arc E u v) :=
  inferInstanceAs (Decidable ((u,v) ∈ E))

def Reach {n : ℕ} (E : Edges n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (Arc E) u v

def parents {n : ℕ} (E : Edges n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (u,v) ∈ E)

def children {n : ℕ} (E : Edges n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (u,v) ∈ E)

def IsRetic {n : ℕ} (E : Edges n) (v : Fin n) : Prop := (parents E v).card = 2

def TreeArc {n : ℕ} (E : Edges n) (u v : Fin n) : Prop :=
  (u,v) ∈ E ∧ (parents E v).card = 1

def ReticTail {n : ℕ} (E : Edges n) (u : Fin n) : Prop :=
  ∃ v : Fin n, (u,v) ∈ E ∧ IsRetic E v

instance {n : ℕ} (E : Edges n) (v : Fin n) : Decidable (IsRetic E v) :=
  inferInstanceAs (Decidable ((parents E v).card = 2))

instance {n : ℕ} (E : Edges n) (u v : Fin n) : Decidable (TreeArc E u v) :=
  inferInstanceAs (Decidable ((u,v) ∈ E ∧ (parents E v).card = 1))

instance {n : ℕ} (E : Edges n) (u : Fin n) : Decidable (ReticTail E u) :=
  inferInstanceAs (Decidable (∃ v : Fin n, (u,v) ∈ E ∧ IsRetic E v))

/-- A directed graph with indexed vertices, leaves and reticulations. -/
structure Network (n k l : ℕ) where
  edges : Edges n
  root : Fin n
  leaf : Fin l → Fin n
  retic : Fin k → Fin n
  parent : Fin k → Bool → Fin n

/-- Choose exactly one parent at each listed reticulation. -/
def switching {n k l : ℕ} (N : Network n k l) (s : Switch k) : Edges n :=
  N.edges.filter (fun e => ∀ i : Fin k, e.2 = N.retic i → e.1 = N.parent i (s i))

/-- Reachable labelled leaves, before duplicate unary clusters are removed. -/
noncomputable def cluster {n l : ℕ} (E : Edges n) (leaf : Fin l → Fin n)
    (v : Fin n) : Finset (Fin l) := by
  classical
  exact Finset.univ.filter (fun x => Reach E v (leaf x))

/-- The image retains distinct clusters. Filtering removes dead branches. -/
noncomputable def graphClades {n l : ℕ} (E : Edges n) (leaf : Fin l → Fin n) : Clades l := by
  classical
  exact (Finset.univ.image (cluster E leaf)).erase ∅

noncomputable def display {n k l : ℕ} (N : Network n k l) (s : Switch k) : Clades l :=
  graphClades (switching N s) N.leaf

def rf {l : ℕ} (A B : Clades l) : ℕ := (A ∆ B).card

/-- The total RF error for any chosen switchings, not necessarily nearest ones. -/
def chosenError {l k : ℕ} (F : (Fin k → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin k → Bool)) : ℕ :=
  rf (Q 0) (F (s 0)) + rf (Q 1) (F (s 1)) + rf (Q 2) (F (s 2))

noncomputable def error {n k l : ℕ} (N : Network n k l) (Q : Fin 3 → Clades l)
    (s : Fin 3 → Switch k) : ℕ :=
  rf (Q 0) (display N (s 0)) + rf (Q 1) (display N (s 1)) +
    rf (Q 2) (display N (s 2))

noncomputable def score {n k l : ℕ} (N : Network n k l) (Q : Fin 3 → Clades l)
    (s : Fin 3 → Switch k) (we wr : ℕ) : ℕ := we * error N Q s + wr * k

/-- The minimum RF cost over reticulation switchings. -/
noncomputable def embeddingCost {n k l : ℕ} (N : Network n k l) (T : Clades l) : ℕ :=
  (Finset.univ : Finset (Switch k)).inf' Finset.univ_nonempty
    (fun s => rf T (display N s))

/-- The source weighted objective, with each input embedded optimally. -/
noncomputable def networkCost {n k l : ℕ} (N : Network n k l)
    (Q : Fin 3 → Clades l) (we wr : ℕ) : ℕ :=
  we * (embeddingCost N (Q 0) + embeddingCost N (Q 1) + embeddingCost N (Q 2)) + wr * k

/-- The finite degree, leaf-label, and parent-list conditions of a planted binary network. -/
def BinaryShape {n k l : ℕ} (N : Network n k l) : Prop :=
  Function.Injective N.leaf ∧ Function.Injective N.retic ∧
  (∀ i : Fin k, N.parent i false ≠ N.parent i true ∧
    parents N.edges (N.retic i) = {N.parent i false, N.parent i true}) ∧
  (∀ v : Fin n,
    if v = N.root then
      (parents N.edges v).card = 0 ∧ (children N.edges v).card = 1
    else if v ∈ Finset.univ.image N.leaf then
      (parents N.edges v).card = 1 ∧ (children N.edges v).card = 0
    else if v ∈ Finset.univ.image N.retic then
      (parents N.edges v).card = 2 ∧ (children N.edges v).card = 1
    else
      (parents N.edges v).card = 1 ∧ (children N.edges v).card = 2) ∧
  (∀ i : Fin l, N.leaf i ≠ N.root ∧ N.leaf i ∉ Finset.univ.image N.retic) ∧
  (∀ i : Fin k, N.retic i ≠ N.root)

instance {n k l : ℕ} (N : Network n k l) : Decidable (BinaryShape N) := by
  unfold BinaryShape
  infer_instance

def Valid {n k l : ℕ} (N : Network n k l) : Prop :=
  BinaryShape N ∧ (∀ v, Reach N.edges N.root v) ∧
    ∀ v, ¬ Relation.TransGen (Arc N.edges) v v

def withoutVertex {n : ℕ} (E : Edges n) (v : Fin n) : Edges n :=
  E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)

/-- Every root-to-witness-leaf path contains the reticulation. -/
def ReticulationVisible {n k l : ℕ} (N : Network n k l) : Prop :=
  ∀ i : Fin k, ∃ x : Fin l,
    ¬ Reach (withoutVertex N.edges (N.retic i)) N.root (N.leaf x)

/-- The undirected graph after deleting the specified directed arc. -/
def undirectedAfter {n : ℕ} (E : Edges n) (u v : Fin n) : Edges n :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e =>
    e ∈ E.erase (u,v) ∨ (e.2,e.1) ∈ E.erase (u,v))

/-- A bridge whose downstream hardwired leaf set is `C` (source Definition 1). -/
def Separated {n k l : ℕ} (N : Network n k l) (C : Finset (Fin l)) : Prop :=
  ∃ u v : Fin n, (u,v) ∈ N.edges ∧ cluster N.edges N.leaf v = C ∧
    ¬ Reach (undirectedAfter N.edges u v) u v

/-- A directed tree-edge path on which every vertex has a reticulation child. -/
def OrderPath {n m : ℕ} (E : Edges n) (p : Fin m → Fin n) : Prop :=
  Function.Injective p ∧ (∀ i : Fin m, ReticTail E (p i)) ∧
    ∀ i j : Fin m, j.val = i.val + 1 → TreeArc E (p i) (p j)

/-- The source's literal attachment permutation, with the tree-path positions fixed.
    This is the same unlabeled graph operation as reordering its internal vertices together
    with their outgoing reticulation arcs. Identity steps are allowed. The endpoints may be arbitrary edge sets. -/
def ReticulationOrderStep {n : ℕ} (E F : Edges n) : Prop :=
  E = F ∨ ∃ m : ℕ, 2 ≤ m ∧ ∃ p t : Fin m → Fin n, ∃ σ : Equiv.Perm (Fin m),
    OrderPath E p ∧
    (∀ i : Fin m, (p i,t i) ∈ E ∧ IsRetic E (t i) ∧
      ∀ r : Fin n, (p i,r) ∈ E → IsRetic E r → r = t i) ∧
    F = (E \ Finset.univ.image (fun i => (p i,t i))) ∪
      Finset.univ.image (fun i => (p i,t (σ i)))

/-- A finite witness list, with the start omitted and endpoint included. -/
def Follows {n : ℕ} (E : Edges n) : Fin n → List (Fin n) → Fin n → Prop
  | u, [], v => u = v
  | u, x :: xs, v => (u,x) ∈ E ∧ Follows E x xs v

instance followsDecidable {n : ℕ} (E : Edges n) (u : Fin n)
    (xs : List (Fin n)) (v : Fin n) : Decidable (Follows E u xs v) := by
  induction xs generalizing u with
  | nil => exact inferInstanceAs (Decidable (u = v))
  | cons x xs ih =>
    letI := ih x
    exact inferInstanceAs (Decidable ((u,x) ∈ E ∧ Follows E x xs v))

/-- A checkable complete directed-reachability matrix. -/
def MatrixCertificate {n : ℕ} (E : Edges n) (M : Fin n → Finset (Fin n))
    (P : Fin n → Fin n → List (Fin n)) : Prop :=
  (∀ u, u ∈ M u) ∧
  (∀ u v, (u,v) ∈ E → v ∈ M u) ∧
  (∀ u v w, v ∈ M u → w ∈ M v → w ∈ M u) ∧
  (∀ u v, v ∈ M u → Follows E u (P u v) v)

instance {n : ℕ} (E : Edges n) (M : Fin n → Finset (Fin n))
    (P : Fin n → Fin n → List (Fin n)) : Decidable (MatrixCertificate E M P) := by
  unfold MatrixCertificate
  infer_instance

def computedCluster {n l : ℕ} (M : Fin n → Finset (Fin n)) (leaf : Fin l → Fin n)
    (v : Fin n) : Finset (Fin l) := Finset.univ.filter (fun x => leaf x ∈ M v)

def computedClades {n l : ℕ} (M : Fin n → Finset (Fin n))
    (leaf : Fin l → Fin n) : Clades l :=
  (Finset.univ.image (computedCluster M leaf)).erase ∅

def witness : Network 14 2 5 where
  edges := {(0,1),(1,2),(1,4),(2,3),(2,11),(3,10),(3,5),(4,5),(4,8),
    (5,6),(6,13),(6,7),(7,9),(7,8),(8,12)}
  root := 0
  leaf := ![9,10,11,12,13]
  retic := ![5,8]
  parent := ![(![3,4] : Fin 2 → Fin 14) ∘ (fun b : Bool => if b then 1 else 0),
              (![4,7] : Fin 2 → Fin 14) ∘ (fun b : Bool => if b then 1 else 0)]

/-- All three inputs have every singleton and the full leaf set. -/
def trivialClades : Clades 5 := {{0},{1},{2},{3},{4},{0,1,2,3,4}}

def inputTrees : Fin 3 → Clades 5 := ![
  trivialClades ∪ {{1,2},{0,4},{0,3,4}},
  trivialClades ∪ {{1,2},{0,3},{0,3,4}},
  trivialClades ∪ {{0,3},{0,3,4},{0,1,3,4}}]

def fourthTree : Clades 5 := trivialClades ∪ {{0,4},{0,1,4},{0,1,2,4}}

def displayTable (s : Switch 2) : Clades 5 :=
  if s 0 then (if s 1 then inputTrees 1 else inputTrees 0)
  else (if s 1 then inputTrees 2 else fourthTree)

def chosenSwitches : Fin 3 → Switch 2 := ![![true,false],![true,true],![false,true]]

def commonCluster : Finset (Fin 5) := {0,3,4}

/-- The literal planted middle input tree, with no reticulations. -/
def middle : Network 10 0 5 where
  edges := {(0,1),(1,2),(1,3),(2,6),(2,7),(3,9),(3,4),(4,5),(4,8)}
  root := 0
  leaf := ![5,6,7,8,9]
  retic := Fin.elim0
  parent := fun i => Fin.elim0 i

def emptySwitches : Fin 3 → Switch 0 := fun _ => Fin.elim0

end VisibleObstruction
