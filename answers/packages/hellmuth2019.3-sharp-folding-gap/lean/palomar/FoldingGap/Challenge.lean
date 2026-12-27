import Mathlib

/-! Standalone Palomar statements for the sharp terminal-folding gap.
The library does not enter this environment. Shared literal graph and tree
models, including explicit families, are copied verbatim from Defs.lean.
Compilation, Comparator and Nanoda have not been run. -/

-- BEGIN SHARED DEFINITIONS
namespace FoldingGap

/-- A literal finite directed graph, with separately supplied adjacency lists. -/
structure Graph (V S : Type*) where
  root : V
  top : V
  leaf : S → V
  parents : V → List V
  children : V → List V
  rank : V → ℕ

def Arc {V S : Type*} (N : Graph V S) (u v : V) : Prop := v ∈ N.children u
abbrev Reach {V S : Type*} (N : Graph V S) := Relation.ReflTransGen (Arc N)

/-- The multi-arc-free specialization of the source's planted network conventions.
    Lists enumerate actual adjacent vertices without repetitions. -/
structure Valid {V S : Type*} (N : Graph V S) : Prop where
  parents_nodup : ∀ v, (N.parents v).Nodup
  children_nodup : ∀ v, (N.children v).Nodup
  adjacency : ∀ u v, Arc N u v ↔ u ∈ N.parents v
  increases : ∀ u v, Arc N u v → N.rank u < N.rank v
  root_parents : N.parents N.root = []
  root_children : N.children N.root = [N.top]
  top_parents : N.parents N.top = [N.root]
  top_branches : 2 ≤ (N.children N.top).length
  leaf_injective : Function.Injective N.leaf
  leaf_parents : ∀ s, (N.parents (N.leaf s)).length = 1
  leaf_children : ∀ s, N.children (N.leaf s) = []
  degrees : ∀ v, v = N.root ∨ (∃ s, v = N.leaf s) ∨
    ((N.parents v).length = 1 ∧ 2 ≤ (N.children v).length) ∨
    (2 ≤ (N.parents v).length ∧ (N.children v).length = 1)

def hybridCount {V S : Type*} [Fintype V] [DecidableEq V] (N : Graph V S) : ℕ :=
  ((Finset.univ : Finset V).filter (fun v => 2 ≤ (N.parents v).length)).card

def Terminal {V S : Type*} (N : Graph V S) : Prop :=
  ∀ v, 2 ≤ (N.parents v).length → ∃ s, N.children v = [N.leaf s]

def Binary {V S : Type*} (N : Graph V S) : Prop :=
  ∀ v, (N.parents v).length ≤ 2 ∧ (N.children v).length ≤ 2

/-- A speciation separates two paths by distinct first child vertices. -/
def Fork {V S : Type*} (N : Graph V S) (v x y : V) : Prop :=
  ∃ a b, Arc N v a ∧ Arc N v b ∧ a ≠ b ∧ Reach N a x ∧ Reach N b y

/-- Full binary Q² from the source: its indexing permits choosing one child
    twice. Ancestry is imposed separately, exactly as in R3. -/
def Speciation {V S : Type*} (N : Graph V S) (v x y : V) : Prop :=
  (Fork N v x x ∨ Fork N v x y ∨ Fork N v y y) ∧
    Reach N v x ∧ v ≠ x ∧ Reach N v y ∧ v ≠ y

inductive Tree (S : Type*) where
  | leaf : S → Tree S
  | node : Tree S → Tree S → Tree S
  deriving DecidableEq

/-- All internal events of this concrete gene subtree are speciations. -/
inductive Realizes {V S : Type*} (N : Graph V S) : Tree S → V → Prop
  | leaf (s : S) : Realizes N (.leaf s) (N.leaf s)
  | node {l r : Tree S} {v x y : V} :
      Realizes N l x → Realizes N r y → Speciation N v x y →
      Realizes N (.node l r) v

/-- Literal event-labeled gene tree: one duplication root above two
    all-speciation subtrees. Its root maps to an actual arc (u,v).
    R1 and R2 are the recursive Realizes rules; the arc and reachability
    conditions are the source's R3 ancestry constraints. -/
def PairReconciles {V S : Type*} (N : Graph V S) (l r : Tree S) : Prop :=
  ∃ u v x y, Arc N u v ∧ Reach N v x ∧ Reach N v y ∧
    Realizes N l x ∧ Realizes N r y

def leaves {S : Type*} : Tree S → List S
  | .leaf s => [s]
  | .node l r => leaves l ++ leaves r

def WellBehaved {S : Type*} [DecidableEq S] : Tree S → Prop
  | .leaf _ => True
  | .node l r => (leaves l).toFinset ≠ (leaves r).toFinset ∧
      WellBehaved l ∧ WellBehaved r

abbrev Species (k : ℕ) := Fin 3 ⊕ Fin k

def aTaxon {k : ℕ} : Species k := Sum.inl 0
def bTaxon {k : ℕ} : Species k := Sum.inl 1
def cTaxon {k : ℕ} : Species k := Sum.inl 2

def triple {k : ℕ} (flip : Bool) : Tree (Species k) :=
  if flip then .node (.leaf aTaxon) (.node (.leaf bTaxon) (.leaf cTaxon))
  else .node (.node (.leaf aTaxon) (.leaf bTaxon)) (.leaf cTaxon)

/-- Add arbitrary many shared outgroups; the remaining index strictly decreases. -/
def pad {k : ℕ} (t : Tree (Species k)) (j : ℕ) : Tree (Species k) :=
  if h : j < k then .node (.leaf (Sum.inr ⟨j,h⟩)) (pad t (j+1)) else t
termination_by k-j
decreasing_by omega

def copyTree (k : ℕ) (flip : Bool) : Tree (Species k) := pad (triple flip) 0

inductive OVertex (k : ℕ) where
  | root | fork | left | right | hybrid
  | stem : Fin k → OVertex k
  | leaf : Species k → OVertex k
  deriving DecidableEq, Fintype

namespace OVertex

def next {k : ℕ} (j : ℕ) : OVertex k :=
  if h : j < k then stem ⟨j,h⟩ else fork

def children {k : ℕ} : OVertex k → List (OVertex k)
  | root => [next 0]
  | fork => [left,right]
  | left => [leaf aTaxon,hybrid]
  | right => [leaf cTaxon,hybrid]
  | hybrid => [leaf bTaxon]
  | stem i => [leaf (Sum.inr i),next (i.val+1)]
  | leaf _ => []

def parents {k : ℕ} : OVertex k → List (OVertex k)
  | root => []
  | fork => if h : 0 < k then [stem ⟨k-1,by omega⟩] else [root]
  | left | right => [fork]
  | hybrid => [left,right]
  | stem i => if h : i.val = 0 then [root]
      else [stem ⟨i.val-1,by have := i.isLt; omega⟩]
  | leaf (Sum.inl s) => if s = 0 then [left] else if s = 1 then [hybrid] else [right]
  | leaf (Sum.inr i) => [stem i]

def rank {k : ℕ} : OVertex k → ℕ
  | root => 0
  | fork => k+1
  | left | right => k+2
  | hybrid => k+3
  | stem i => i.val+1
  | leaf _ => k+4

end OVertex

def witness (k : ℕ) : Graph (OVertex k) (Species k) where
  root := .root
  top := OVertex.next 0
  leaf := .leaf
  parents := OVertex.parents
  children := OVertex.children
  rank := OVertex.rank

/-- Internal gene vertices are retained, while the two final arcs of each
    species are identified. This is Definition 5 applied to Definition 7
    of Hellmuth--Huber--Moulton, not maximal-subtree folding. -/
inductive FVertex (k : ℕ) where
  | root | dup
  | stem : Bool → Fin k → FVertex k
  | crown : Bool → FVertex k
  | cherry : Bool → FVertex k
  | hybrid : Species k → FVertex k
  | leaf : Species k → FVertex k
  deriving DecidableEq, Fintype

namespace FVertex

def next {k : ℕ} (i : Bool) (j : ℕ) : FVertex k :=
  if h : j < k then stem i ⟨j,h⟩ else crown i

/-- Parent of a terminal gene occurrence before its final arc is folded. -/
def site {k : ℕ} (i : Bool) : Species k → FVertex k
  | Sum.inr j => stem i j
  | Sum.inl s => if s = 0 then (if i then crown i else cherry i)
      else if s = 1 then cherry i else (if i then cherry i else crown i)

def children {k : ℕ} : FVertex k → List (FVertex k)
  | root => [dup]
  | dup => [next false 0,next true 0]
  | stem i j => [hybrid (Sum.inr j),next i (j.val+1)]
  | crown i => if i then [hybrid aTaxon,cherry i] else [cherry i,hybrid cTaxon]
  | cherry i => if i then [hybrid bTaxon,hybrid cTaxon] else [hybrid aTaxon,hybrid bTaxon]
  | hybrid s => [leaf s]
  | leaf _ => []

def parents {k : ℕ} : FVertex k → List (FVertex k)
  | root => []
  | dup => [root]
  | stem i j => if h : j.val = 0 then [dup]
      else [stem i ⟨j.val-1,by have := j.isLt; omega⟩]
  | crown i => if h : 0 < k then [stem i ⟨k-1,by omega⟩] else [dup]
  | cherry i => [crown i]
  | hybrid s => [site false s,site true s]
  | leaf s => [hybrid s]

def rank {k : ℕ} : FVertex k → ℕ
  | root => 0
  | dup => 1
  | stem _ j => j.val+2
  | crown _ => k+2
  | cherry _ => k+3
  | hybrid _ => k+4
  | leaf _ => k+5


end FVertex

def folded (k : ℕ) : Graph (FVertex k) (Species k) where
  root := .root
  top := .dup
  leaf := .leaf
  parents := FVertex.parents
  children := FVertex.children
  rank := FVertex.rank


end FoldingGap
-- END SHARED DEFINITIONS

namespace FoldingGapChallenge
open FoldingGap

theorem terminal_factor {V W S : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype S]
    (F : FoldingGap.Graph V S) (N : FoldingGap.Graph W S) (hf : Valid F) (ht : Terminal F)
    (hp : 1 ≤ hybridCount N) :
    hybridCount F ≤ Fintype.card S * hybridCount N ∧
      hybridCount F - hybridCount N ≤ Fintype.card S - 1 := by
  sorry

theorem sharp_terminal_gap (k : ℕ) :
    Fintype.card (Species k) = k+3 ∧
    WellBehaved (copyTree k false) ∧ WellBehaved (copyTree k true) ∧
    (∀ s, (leaves (copyTree k false) ++ leaves (copyTree k true)).count s = 2) ∧
    Valid (folded k) ∧ Binary (folded k) ∧ Terminal (folded k) ∧
    PairReconciles (folded k) (copyTree k false) (copyTree k true) ∧
    hybridCount (folded k) = k+3 ∧
    Valid (witness k) ∧ Binary (witness k) ∧
    PairReconciles (witness k) (copyTree k false) (copyTree k true) ∧
    hybridCount (witness k) = 1 ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W] (N : FoldingGap.Graph W (Species k)),
      Valid N → PairReconciles N (copyTree k false) (copyTree k true) → 1 ≤ hybridCount N) ∧
    hybridCount (folded k) - hybridCount (witness k) = k+2 := by
  sorry

end FoldingGapChallenge
