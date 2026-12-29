import TimeConsistentEnumeration.Defs

namespace TimeConsistentEnumeration
namespace EventGraph

variable {V L S P : Type*} [DecidableEq L]

inductive Kind | leaf | speciation | duplication | transfer
  deriving DecidableEq, BEq

inductive GadgetVertex | duplication | outer | inner | leafA | leafB | leafC
  deriving DecidableEq, BEq

/-- A concrete finite signature computed from an event-labelled gene tree.
`below` is the set of species below a vertex after transfer edges are removed.
No consistency property of the signature is assumed in the algebraic
attachment identities below; consequently they apply in particular to every
gene tree satisfying the source paper's O1--O3 conditions. -/
structure Gene (V L : Type*) where
  vertices : List V
  root : V
  kind : V → Kind
  below : V → Finset L
  children : V → List V
  transfers : List (V × V)

def timed (k : Kind) : Bool := k == .duplication || k == .transfer

def location (g : Gene V L) (lca : Finset L → S)
    (gene : V → P) (species : S → P) (u : V) : P :=
  if timed (g.kind u) then gene u else species (lca (g.below u))

/-- A1 and A3, grouped by their originating gene vertex. -/
def localArcs (g : Gene V L) (lca : Finset L → S)
    (gene : V → P) (species : S → P) (u : V) : List (P × P) :=
  (g.children u).map (fun v =>
    (location g lca gene species u, location g lca gene species v)) ++
  (if timed (g.kind u) then [(gene u, species (lca (g.below u)))] else [])

/-- A4: the donor/recipient LCA precedes the transfer event. -/
def transferArcs (g : Gene V L) (lca : Finset L → S)
    (gene : V → P) (species : S → P) : List (P × P) :=
  g.transfers.map (fun e =>
    (species (lca (g.below e.1 ∪ g.below e.2)), gene e.1))

/-- The actual auxiliary relation, with A2 saturated to strict species
ancestry. Saturation adds paths only and preserves acyclicity. The map `gene`
may omit the isolated gene copies of speciation and leaf vertices. -/
def auxiliary (g : Gene V L) (lca : Finset L → S) (ancestor : S → S → Prop)
    (gene : V → P) (species : S → P) (x y : P) : Prop :=
  (x,y) ∈ g.vertices.flatMap (localArcs g lca gene species) ∨
  (x,y) ∈ transferArcs g lca gene species ∨
  ∃ u v, ancestor u v ∧ x = species u ∧ y = species v

abbrev Triple (L : Type*) := Finset L × L

/-- The ingroup is unordered; ab|c and ba|c are one requirement. -/
def across (X Y : Finset L) (q : Triple L) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ Y,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ q = ({a,b},c)

/-- Informative triples in the source model: speciation triples and the two
orientations across each transfer edge. -/
def informative (g : Gene V L) (q : Triple L) : Prop :=
  (∃ u ∈ g.vertices, g.kind u = .speciation ∧
    ∃ x ∈ g.children u, ∃ y ∈ g.children u,
      x ≠ y ∧ across (g.below x) (g.below y) q) ∨
  ∃ e ∈ g.transfers,
    across (g.below e.1) (g.below e.2) q ∨
    across (g.below e.2) (g.below e.1) q

def attach (g : Gene V L) (a b c : L) : Gene (V ⊕ GadgetVertex) L where
  vertices := g.vertices.map Sum.inl ++
    [.inr .duplication, .inr .outer, .inr .inner,
     .inr .leafA, .inr .leafB, .inr .leafC]
  root := .inr .duplication
  kind
    | .inl u => g.kind u
    | .inr .duplication => .duplication
    | .inr .outer | .inr .inner => .speciation
    | .inr .leafA | .inr .leafB | .inr .leafC => .leaf
  below
    | .inl u => g.below u
    | .inr .duplication => g.below g.root ∪ {a,b,c}
    | .inr .outer => {a,b,c}
    | .inr .inner => {a,b}
    | .inr .leafA => {a}
    | .inr .leafB => {b}
    | .inr .leafC => {c}
  children
    | .inl u => (g.children u).map Sum.inl
    | .inr .duplication => [.inl g.root, .inr .outer]
    | .inr .outer => [.inr .inner, .inr .leafC]
    | .inr .inner => [.inr .leafA, .inr .leafB]
    | .inr .leafA | .inr .leafB | .inr .leafC => []
  transfers := g.transfers.map (fun e => (.inl e.1, .inl e.2))

def attachedGene : (V ⊕ GadgetVertex) → Option (V ⊕ S)
  | .inl u => some (.inl u)
  | .inr _ => none

def attachedSpecies (s : S) : Option (V ⊕ S) := some (.inr s)

def actualEmbedding : Option (V ⊕ S) → ((V ⊕ GadgetVertex) ⊕ S)
  | none => .inl (.inr .duplication)
  | some (.inl u) => .inl (.inl u)
  | some (.inr s) => .inr s

def extraArcs (lca : Finset L → S) (a b c : L) :
    (V ⊕ S) → (V ⊕ S) → Prop :=
  TripleArcs (.inr (lca {a,b,c})) (.inr (lca {a,b}))
    (.inr (lca {a})) (.inr (lca {b})) (.inr (lca {c}))

def rootTargets (g : Gene V L) (lca : Finset L → S) (a b c : L)
    (v : V ⊕ S) : Prop :=
  v = location g lca Sum.inl Sum.inr g.root ∨
  v = .inr (lca {a,b,c}) ∨
  v = .inr (lca (g.below g.root ∪ {a,b,c}))

/-- The only LCA facts used by the gadget. Every rooted species tree, ordered
by ancestry, has this structure: LCA is infimum and taxa are maximal nodes. -/
structure SpeciesLCA (L S : Type*) [DecidableEq L] [SemilatticeInf S] where
  leaf : L → S
  leaf_injective : Function.Injective leaf
  leaf_maximal : ∀ a, IsMax (leaf a)
  lca : Finset L → S
  singleton : ∀ a, lca {a} = leaf a
  pair : ∀ a b, lca {a,b} = leaf a ⊓ leaf b
  triple : ∀ a b c, lca {a,b,c} = (leaf a ⊓ leaf b) ⊓ leaf c

def displays [SemilatticeInf S] (s : SpeciesLCA L S) (q : Triple L) : Prop :=
  s.lca (insert q.2 q.1) < s.lca q.1

def timeConsistent [SemilatticeInf S] (g : Gene V L) (s : SpeciesLCA L S) : Prop :=
  (∀ q, informative g q → displays s q) ∧
    Acyclic (auxiliary g s.lca (· < ·) Sum.inl Sum.inr)

/-- The augmented graph omits isolated speciation/leaf gene copies. This is
the source characterization on precisely the non-isolated vertex universe. -/
def attachedTimeConsistent [SemilatticeInf S] (g : Gene V L)
    (s : SpeciesLCA L S) (a b c : L) : Prop :=
  (∀ q, informative (attach g a b c) q → displays s q) ∧
    Acyclic (auxiliary (attach g a b c) s.lca (· < ·)
      attachedGene attachedSpecies)

/-- A valid oriented spelling of one unordered informative triple. -/
structure Query (L : Type*) where
  a : L
  b : L
  c : L
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def Query.triple (q : Query L) : Triple L := ({q.a,q.b},q.c)

/-- Packaging the finite vertex type allows iteration without identifying
fresh gadget vertices with existing gene vertices. -/
structure PackedGene (L : Type*) where
  Vertex : Type
  data : Gene Vertex L

def attachOne (g : PackedGene L) (q : Query L) : PackedGene L :=
  ⟨g.Vertex ⊕ GadgetVertex, attach g.data q.a q.b q.c⟩

def attachMany (g : PackedGene L) : List (Query L) → PackedGene L
  | [] => g
  | q :: qs => attachMany (attachOne g q) qs

end EventGraph
end TimeConsistentEnumeration
