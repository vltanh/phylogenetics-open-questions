import Mathlib

/-!
Literal directed-edge operations for the hand graph bridge.  The graph is an
actual edge relation on a finite vertex type, not a record containing an assumed
normal-form correspondence.  Fresh subdivision vertices have type `Option V`.
The old reticulation vertex is removed, then the fresh vertex is renamed back.
-/

namespace HeadComponents.Literal

variable {V I : Type*}

abbrev Digraph (V : Type*) := V → V → Prop

def deleteArc (E : Digraph V) (a b : V) : Digraph V :=
  fun x y => E x y ∧ ¬ (x = a ∧ y = b)

/-- `none` is a genuinely fresh subdivision vertex. -/
def subdivide (E : Digraph V) (a b : V) : Digraph (Option V)
  | some x, some y => deleteArc E a b x y
  | some x, none => x = a
  | none, some y => y = b
  | none, none => False

def adjacent (E : Digraph V) (x y : V) : Prop := E x y ∨ E y x

def withinTwo (E : Digraph V) (x y : V) : Prop :=
  x = y ∨ adjacent E x y ∨ ∃ z, adjacent E x z ∧ adjacent E z y

/-- Removing a degree-(1,1) vertex, including the vertex itself. -/
def suppress (E : Digraph V) (v p h : V) : Digraph V :=
  fun x y => x ≠ v ∧ y ≠ v ∧ (E x y ∨ (x = p ∧ y = h))

/-- The literal delete, subdivide, suppress, reattach sequence, with fresh head. -/
def finished (E : Digraph V) (u v p h a b : V) : Digraph (Option V) :=
  fun x y => suppress (subdivide (deleteArc E u v) a b) (some v) (some p) (some h) x y ∨
    (x = some u ∧ y = none)

def reuse [DecidableEq V] (v x : V) : Option V := if x = v then none else some x

/-- The usual three-arc head rewiring, keeping the old name for the fresh head. -/
def headRewire (E : Digraph V) (u v p h a b : V) : Digraph V :=
  fun x y => deleteArc (deleteArc (deleteArc (deleteArc E u v) p v) v h) a b x y ∨
    (x = p ∧ y = h) ∨ (x = u ∧ y = v) ∨
    (x = a ∧ y = v) ∨ (x = v ∧ y = b)

/-- Cardinalities of the actual finite incoming and outgoing neighbor sets. -/
noncomputable def inDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E y x}
noncomputable def outDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E x y}

/-- An increasing natural-number ranking is a concrete acyclicity witness. -/
def Ranked (E : Digraph V) : Prop := ∃ r : V → ℕ, ∀ x y, E x y → r x < r y

/-- Literal rooted graph data; our network statements use finite vertex types. -/
structure Rooted (V A : Type*) where
  edge : Digraph V
  root : V
  taxon : V → Option A

namespace Rooted

variable {A : Type*}

def withEdges (G : Rooted V A) (E : Digraph V) : Rooted V A :=
  ⟨E, G.root, G.taxon⟩

/-- Binary degrees and distinct leaf labels, with exactly the designated
    reticulation. No component or move correspondence is included here. -/
def Shape (G : Rooted V A) (v : V) : Prop :=
  G.root ≠ v ∧ G.taxon G.root = none ∧ G.taxon v = none ∧
  inDegree G.edge G.root = 0 ∧ outDegree G.edge G.root = 1 ∧
  inDegree G.edge v = 2 ∧ outDegree G.edge v = 1 ∧
  (∀ x, x ≠ G.root → x ≠ v → inDegree G.edge x = 1 ∧
    ((G.taxon x = none ∧ outDegree G.edge x = 2) ∨
      (G.taxon x ≠ none ∧ outDegree G.edge x = 0))) ∧
  (∀ x y a, G.taxon x = some a → G.taxon y = some a → x = y)

def IsTierOne (G : Rooted V A) (v : V) : Prop := Ranked G.edge ∧ G.Shape v

/-- A literal nontrivial distance-1 head operation between valid tier-one graphs.
    The output is defined by the fresh-vertex procedure, not by coordinate rules. -/
def HeadMove [DecidableEq V] (G H : Rooted V A) : Prop :=
  G.root = H.root ∧ G.taxon = H.taxon ∧
  ∃ u v p h a b,
    G.IsTierOne v ∧ H.IsTierOne v ∧ u ≠ p ∧ u ≠ v ∧ p ≠ v ∧ h ≠ v ∧
    a ≠ v ∧ b ≠ v ∧ deleteArc G.edge u v a b ∧
    (∀ x, G.edge x v ↔ x = u ∨ x = p) ∧
    (∀ y, G.edge v y ↔ y = h) ∧
    H.edge = (fun x y => finished G.edge u v p h a b (reuse v x) (reuse v y)) ∧
    withinTwo (subdivide (deleteArc G.edge u v) a b) (some v) none

end Rooted

/-- Concrete port vertices. `outside` can contain any finite remaining graph. -/
inductive Port (I : Type*) where
  | outside : I → Port I
  | u | p | v | h | a | b
  deriving DecidableEq, Fintype

namespace Port

variable (K : Digraph (Port I))

/-- The background contains neither of the two internal patch vertices. -/
def splitContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ v ∧ x ≠ h ∧ y ≠ v ∧ y ≠ h

def splitBefore : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = v ∧ y = h) ∨ (x = h ∧ y = a) ∨ (x = h ∧ y = b)

def splitAfter : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = h) ∨
    (x = h ∧ y = v) ∨ (x = h ∧ y = a) ∨ (x = v ∧ y = b)

/-- The side/focus interchange has no background edges out of p or at v. -/
def swapContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ p ∧ x ≠ v ∧ y ≠ v

def swapBefore : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = a) ∨ (x = v ∧ y = h)

def swapAfter : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = h) ∨ (x = v ∧ y = a)

def splitOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap v h
  | v => Equiv.swap h b
  | h => Equiv.swap v b
  | _ => Equiv.refl _

def splitInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | v => Equiv.swap p h
  | h => Equiv.swap v p
  | b => Equiv.swap h v
  | _ => Equiv.refl _

def swapOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap a h
  | v => Equiv.swap a h
  | _ => Equiv.refl _

def swapInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | a => Equiv.swap p v
  | h => Equiv.swap p v
  | _ => Equiv.refl _

end Port
end HeadComponents.Literal
