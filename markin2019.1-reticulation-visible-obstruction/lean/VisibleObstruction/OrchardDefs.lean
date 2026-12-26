module
public import VisibleObstruction.Defs

@[expose] public section

-- BEGIN SHARED ORCHARD DEFINITIONS
namespace VisibleObstruction

/-!
Source-reviewed, uncompiled orchard certificate.  The reductions are the binary
planted-network conventions in Cardona--Ribas--Pons, Generation of Orchard and
Tree-Child Networks, Sections 2--3 (doi:10.1007/s11538-023-01239-z).
A trivial planted network retains its root-to-leaf edge.

No graph-existence assumptions are encoded; all reductions act on literal edges.
-/

-- BEGIN DEFINITIONS

abbrev OrchardState (n : ℕ) := Edges n × Finset (Fin n)

/-- Vertex suppression, used only after the indicated degree becomes (1,1). -/
def suppressVertex {n : ℕ} (E : Edges n) (v : Fin n) : Edges n :=
  E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪ (parents E v).product (children E v)

/-- A literal cherry reduction: delete x and suppress its common parent p. -/
def CherryReduction {n : ℕ} (root : Fin n) (S T : OrchardState n)
    (x y p g : Fin n) : Prop :=
  x ≠ y ∧ x ∈ S.2 ∧ y ∈ S.2 ∧ p ≠ root ∧ p ∉ S.2 ∧
  parents S.1 x = {p} ∧ parents S.1 y = {p} ∧
  children S.1 p = {x,y} ∧ parents S.1 p = {g} ∧
  T.1 = suppressVertex (S.1.erase (p,x)) p ∧ T.2 = S.2.erase x

/-- A literal reticulated cherry reduction, x being the reticulation leaf.
Delete p→r, then suppress r and p.  q is the other parent of r; g parents p. -/
def ReticCherryReduction {n : ℕ} (root : Fin n) (S T : OrchardState n)
    (x y p r q g : Fin n) : Prop :=
  x ≠ y ∧ x ∈ S.2 ∧ y ∈ S.2 ∧ p ≠ r ∧ p ≠ q ∧
  p ≠ root ∧ r ≠ root ∧ p ∉ S.2 ∧ r ∉ S.2 ∧
  parents S.1 x = {r} ∧ parents S.1 y = {p} ∧
  parents S.1 r = {p,q} ∧ children S.1 r = {x} ∧
  children S.1 p = {y,r} ∧ parents S.1 p = {g} ∧
  T.1 = suppressVertex (suppressVertex (S.1.erase (p,r)) r) p ∧ T.2 = S.2

instance {n : ℕ} (root : Fin n) (S T : OrchardState n) (x y p g : Fin n) :
    Decidable (CherryReduction root S T x y p g) := by
  unfold CherryReduction
  infer_instance

instance {n : ℕ} (root : Fin n) (S T : OrchardState n) (x y p r q g : Fin n) :
    Decidable (ReticCherryReduction root S T x y p r q g) := by
  unfold ReticCherryReduction
  infer_instance

/-- All reduction parameters are actual vertices and actual leaf labels. -/
def OrchardStep {n : ℕ} (root : Fin n) (S T : OrchardState n) : Prop :=
  (∃ x y p g, CherryReduction root S T x y p g) ∨
  (∃ x y p r q g, ReticCherryReduction root S T x y p r q g)

/-- The usual reduction-to-one-leaf definition; the initial graph's binary
network validity is asserted separately, as it is for the concrete witness. -/
def IsOrchard {n : ℕ} (root : Fin n) (S : OrchardState n) : Prop :=
  ∃ x ∈ S.2,
    Relation.ReflTransGen (OrchardStep root) S ({(root,x)}, {x})

/-- Suppressed vertices no longer belong to the active vertex set. -/
def activeVertices {n : ℕ} (E : Edges n) : Finset (Fin n) :=
  E.biUnion (fun e => {e.1,e.2})

/-- A finite validity certificate for each intermediate graph: all active
vertices have the required degrees, leaves are exactly the surviving labels,
and the numerical order is a topological order.  Unique root plus acyclicity
and positive indegrees elsewhere imply root connectivity. -/
def OrchardStateValid {n : ℕ} (root : Fin n) (S : OrchardState n) : Prop :=
  root ∈ activeVertices S.1 ∧ S.2.Nonempty ∧ root ∉ S.2 ∧
  S.2 ⊆ activeVertices S.1 ∧
  (∀ e ∈ S.1, e.1.val < e.2.val) ∧
  (∀ v ∈ activeVertices S.1,
    if v = root then
      (parents S.1 v).card = 0 ∧ (children S.1 v).card = 1
    else if v ∈ S.2 then
      (parents S.1 v).card = 1 ∧ (children S.1 v).card = 0
    else
      ((parents S.1 v).card = 1 ∧ (children S.1 v).card = 2) ∨
      ((parents S.1 v).card = 2 ∧ (children S.1 v).card = 1))

instance {n : ℕ} (root : Fin n) (S : OrchardState n) :
    Decidable (OrchardStateValid root S) := by
  unfold OrchardStateValid
  infer_instance

-- Core vertices: root=0, leaves a=9,b=10,c=11,d=12,e=13.
def orchard0 : OrchardState 14 :=
  ({(0,1),(1,2),(1,4),(2,3),(2,11),(3,5),(3,10),(4,5),(4,8),
    (5,6),(6,7),(6,13),(7,8),(7,9),(8,12)}, {9,10,11,12,13})

def orchard1 : OrchardState 14 :=
  ({(0,1),(1,2),(1,4),(2,3),(2,11),(3,5),(3,10),(4,5),(4,12),
    (5,6),(6,9),(6,13)}, {9,10,11,12,13})

def orchard2 : OrchardState 14 :=
  ({(0,1),(1,2),(1,4),(2,3),(2,11),(3,5),(3,10),(4,5),(4,12),(5,13)},
    {10,11,12,13})

def orchard3 : OrchardState 14 :=
  ({(0,1),(1,2),(1,4),(2,10),(2,11),(4,12),(4,13)}, {10,11,12,13})

def orchard4 : OrchardState 14 :=
  ({(0,1),(1,4),(1,11),(4,12),(4,13)}, {11,12,13})

def orchard5 : OrchardState 14 :=
  ({(0,1),(1,11),(1,13)}, {11,13})

def orchard6 : OrchardState 14 := ({(0,13)}, {13})


end VisibleObstruction
-- END SHARED ORCHARD DEFINITIONS
