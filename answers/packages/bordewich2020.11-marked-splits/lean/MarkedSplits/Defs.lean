module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Push

@[expose] public noncomputable section

namespace MarkedSplits

abbrev V := Sum ℕ ℕ
abbrev Arc := V × V
abbrev Triple := ℕ × ℕ × ℕ

def tips (X : Finset ℕ) : Finset V := X.image Sum.inl
structure Graph where
  vertices : Finset V
  arcs : Finset Arc
  root : V

def pre (A : Finset Arc) (v : V) := (A.filter fun e => e.2 = v).image Prod.fst
def post (A : Finset Arc) (v : V) := (A.filter fun e => e.1 = v).image Prod.snd

def net (G : Graph) (X : Finset ℕ) : Prop :=
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  tips X ⊆ G.vertices ∧ (∀ x, Sum.inl x ∈ G.vertices → x ∈ X) ∧
  G.root ∈ G.vertices ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  ∀ v ∈ G.vertices,
    let d := ((pre G.arcs v).card, (post G.arcs v).card)
    if X.card = 1 then v = G.root ∧ v ∈ tips X ∧ d = (0,0) else
    if v = G.root then v ∉ tips X ∧ d = (0,2) else
    if v ∈ tips X then d = (1,0) else d = (1,2) ∨ d = (2,1)

def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card
def tree (G : Graph) (X : Finset ℕ) : Prop := X.Nonempty ∧ net G X ∧ rank G = 0

def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v

def relTriples (A : Finset Arc) (Y : Finset ℕ) : Finset Triple := by
  classical
  exact (Y ×ˢ (Y ×ˢ Y)).filter fun ⟨x,y,z⟩ => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ v, reaches A v (.inl x) ∧ reaches A v (.inl y) ∧ ¬ reaches A v (.inl z)

def switching (N : Graph) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (pre A v).card = 1


abbrev Row := Finset (Finset ℕ)

structure Profile where
  taxa : Finset ℕ
  rows : Fin 4 → Row

abbrev Forest := Finset (Finset V)
def plant : V := .inr 0

def good (P : Profile) : Prop := 2 ≤ P.taxa.card ∧ ∀ i,
  (P.rows i).card = P.taxa.card-2 ∧
  (∀ C ∈ P.rows i, C ⊆ P.taxa ∧ C ≠ P.taxa ∧ 2 ≤ C.card) ∧
  ∀ C ∈ P.rows i, ∀ D ∈ P.rows i, Disjoint C D ∨ C ⊆ D ∨ D ⊆ C

def desc (A : Finset Arc) (X : Finset ℕ) (v : V) : Finset ℕ := by
  classical
  exact X.filter fun x => reaches A v (.inl x)

def clades (N : Graph) (A : Finset Arc) (X : Finset ℕ) : Row := by
  classical
  exact (N.vertices.image (desc A X)).filter fun C => 2 ≤ C.card ∧ C ≠ X

def feasibleWitness (N : Graph) (P : Profile) (k : ℕ) := net N P.taxa ∧ rank N ≤ k ∧
  ∀ i, ∃ A, switching N A ∧ clades N A P.taxa = P.rows i

structure Coloured where
  G : Graph
  paths : Fin 4 → Finset Arc

def compact (P : Profile) (H : Coloured) : Prop :=
  let G := H.G
  G.root ∈ G.vertices ∧ G.root ∉ tips P.taxa ∧ tips P.taxa ⊆ G.vertices ∧
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  (∀ v ∈ G.vertices,
    (if v = G.root then (pre G.arcs v).card = 0 else 1 ≤ (pre G.arcs v).card) ∧
    (post G.arcs v).card = (if v = G.root then 1 else if v ∈ tips P.taxa then 0 else 2)) ∧
  (∀ e ∈ G.arcs, ∃ i, e ∈ H.paths i) ∧ ∀ i,
    let A := H.paths i
    A ⊆ G.arcs ∧
    (∀ x ∈ P.taxa, reaches A G.root (.inl x)) ∧
    (∀ e ∈ A, (pre A e.2).card = 1 ∧ reaches A G.root e.1 ∧ ∃ x ∈ P.taxa, reaches A e.2 (.inl x)) ∧
    clades G A P.taxa = P.rows i

def hidden (H : Coloured) : Finset V := by
  classical
  exact H.G.vertices.filter fun v =>
    (post H.G.arcs v).card = 2 ∧ ∀ i, (post (H.paths i) v).card < 2

def fullyVisited (H : Coloured) : Prop := ∀ v ∈ hidden H, ∀ i, (post (H.paths i) v).Nonempty

def WidthLE (H : Coloured) (w : ℕ) : Prop := ∀ i (S : Finset V), S ⊆ hidden H →
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ reaches (H.paths i) u v) → S.card ≤ w

def undirected (A : Finset Arc) (a b : V) : Prop :=
  Relation.ReflTransGen (fun u v => (u,v) ∈ A ∨ (v,u) ∈ A) a b

def labelVertex (G : Graph) : V → V
  | .inl x => .inl x
  | .inr _ => G.root

def deletionForest (H : Coloured) (X : Finset ℕ) : Forest := by
  classical
  let Y := insert plant (tips X)
  let A := H.G.arcs.filter (fun e => (pre H.G.arcs e.2).card ≤ 1)
  exact Y.image (fun a => Y.filter fun b => undirected A (labelVertex H.G a) (labelVertex H.G b))

def restrictForest (F : Forest) (X : Finset ℕ) : Forest :=
  (F.image (fun C => C ∩ insert plant (tips X))).filter Finset.Nonempty

def agrees (P Q : Profile) (H : Coloured) : Prop :=
  P.taxa ⊆ Q.taxa ∧ ∀ i, clades H.G (H.paths i) P.taxa = P.rows i

def onHull (G : Graph) (A : Finset Arc) (C : Finset V) (v : V) : Prop :=
  ∃ a ∈ C, labelVertex G a = v ∨ ∃ b ∈ C,
    ¬ undirected (A.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)) (labelVertex G a) (labelVertex G b)

/-- The selected arc is subdivided once and a new pendant taxon is attached. -/
def insertMarker (G : Graph) (p c u z : V) : Graph :=
  ⟨insert u (insert z G.vertices),
    insert (p,u) (insert (u,c) (insert (u,z) (G.arcs.erase (p,c)))), G.root⟩

/-- Subdivide a selected arc in a colour image. A colour that does not use the
old arc retains all its arcs. -/
def splitArc (A : Finset Arc) (p c u : V) : Finset Arc :=
  if (p,c) ∈ A then insert (p,u) (insert (u,c) (A.erase (p,c))) else A

def extendImage (A : Finset Arc) (p c u z : V) : Finset Arc :=
  insert (p,u) (insert (u,z) (splitArc A p c u))

/-- Predecessors are queried by their strict order in the remaining points. -/
def frontier (predecessor : V → V → Bool) (points : Finset V) : Finset V :=
  points.filter (fun v => ∀ u ∈ points, predecessor u v = false)

def extensions (predecessor : V → V → Bool) (w : ℕ) :
    ℕ → Finset V → Finset (List V)
  | 0, pts => if pts = ∅ then {[]} else ∅
  | fuel+1, pts =>
    if pts = ∅ then {[]}
    else
      let ready := frontier predecessor pts
      if ready.card ≤ w then
        ready.biUnion fun v =>
          (extensions predecessor w fuel (pts.erase v)).image (List.cons v)
      else ∅

/-- A complete order that chooses an available point at every step appears
in the finite family whenever the successive frontiers meet the width bound. -/
inductive AvailableOrder (predecessor : V → V → Bool) (w : ℕ) : Finset V → List V → Prop where
  | empty : AvailableOrder predecessor w ∅ []
  | next {pts : Finset V} {v : V} {tail : List V} :
      v ∈ frontier predecessor pts → (frontier predecessor pts).card ≤ w →
      AvailableOrder predecessor w (pts.erase v) tail →
      AvailableOrder predecessor w pts (v :: tail)

end MarkedSplits
