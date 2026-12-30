module

public import GalledMinors.WidthDefs

@[expose] public section
namespace GalledMinors

noncomputable section

/-- Only hybrid indegree and outdegree are restricted. There is no bound
on the number of children of a tree vertex. -/
structure Bicombining {V : Type} (A : V → V → Prop) (o : V) : Prop where
  acyclic : ∀ v, ¬ Relation.TransGen A v v
  reachable : ∀ v, Relation.ReflTransGen A o v
  root_in : ∀ v, ¬ A v o
  binary_parents : ∀ u v y, A u y → A v y → u ≠ v → Hybrid A y
  child : ∀ r, Hybrid A r → One A r

def Down {V : Type} (A : V → V → Prop) (r x : V) : Prop :=
  Relation.ReflTransGen A r x

def ClosedCuts {V : Type} (A : V → V → Prop) : Prop :=
  ∀ r, Hybrid A r → ∀ x y, A x y → y ≠ r → (Down A r x ↔ Down A r y)

def touches {V : Type} (R : V → V → Prop) (x : V) : Prop :=
  ∃ y, R x y ∨ R y x

/-- Two internally vertex-disjoint routes with disjoint undirected edges.
For distinct endpoints this is the common-cycle test for membership in a
nontrivial biconnected component. -/
def SameBlob {V : Type} (A : V → V → Prop) (r s : V) : Prop :=
  r ≠ s ∧ ∃ R S : V → V → Prop,
  (∀ x y, R x y → Undirected A x y) ∧
  (∀ x y, S x y → Undirected A x y) ∧
  Relation.ReflTransGen R r s ∧ Relation.ReflTransGen S r s ∧
  (∀ x, touches R x → touches S x → x = r ∨ x = s) ∧
  (∀ x y, R x y → ¬ S x y ∧ ¬ S y x)

def BlobGalled {V : Type} (A : V → V → Prop) : Prop :=
  ∀ r s, Hybrid A r → Hybrid A s → Relation.TransGen A r s → ¬ SameBlob A r s

def off {V : Type} (R : V → V → Prop) (r x y : V) : Prop :=
  x ≠ r ∧ y ≠ r ∧ R x y

def married {V : Type} (A : V → V → Prop) (H : Finset V) (u v : V) : Prop :=
  Undirected A u v ∨ (u ≠ v ∧ ∃ w ∈ H, A u w ∧ A v w)

end

end GalledMinors
