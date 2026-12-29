module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Function.Iterate

@[expose] public section
namespace CassThreeTrees

/-- A cluster mask marks its taxa in the low eight bits. -/
abbrev Cluster := Nat

def atoms : List Cluster := [1, 2, 4, 8, 16, 32, 64, 128]

def taxa : Cluster := 255

def firstTree : List Cluster := [3, 15, 12, 240, 144, 96]

def secondTree : List Cluster := [31, 5, 13, 29, 96, 224]

def thirdTree : List Cluster := [113, 241, 14, 12, 48, 112]

def wanted : List Cluster := (firstTree ++ secondTree ++ thirdTree).eraseDups

def compatible (a b : Cluster) : Bool :=
  let shared := a &&& b
  shared == 0 || shared == a || shared == b

def laminar (clusters : List Cluster) : Bool :=
  clusters.all fun a => clusters.all (compatible a)

def restrict (clusters : List Cluster) (ground : Cluster) : List Cluster :=
  ((clusters.map fun c => c &&& ground).filter (· != 0)).eraseDups

def nearby (haveSeen : List Cluster) : List Cluster :=
  wanted.filter fun b => haveSeen.contains b || haveSeen.any (fun a => !compatible a b)

def incompatibilityStep (a b : Cluster) : Prop :=
  a ∈ wanted ∧ b ∈ wanted ∧ compatible a b = false

def deletionTriple (x : Fin 8) : Cluster × Cluster × Cluster :=
  match x.val with
  | 0 => (28, 48, 144)
  | 1 => (29, 48, 144)
  | 2 => (3, 9, 10)
  | 3 => (3, 5, 6)
  | _ => (3, 5, 14)

structure Network where
  children : Array (List Nat)
  labels : Array Cluster

def parents (G : Network) (v : Nat) : List Nat :=
  (List.range G.children.size).filter fun u => G.children[u]!.contains v

def networkChecks (G : Network) : Bool :=
  let N := G.children.size
  let degrees := (List.range N).all fun v =>
    let children := G.children[v]!
    let incoming := (parents G v).length
    children.all (fun w => v < w && w < N) &&
    children.eraseDups == children &&
    (if v = 0 then incoming == 0 && children.length == 2
     else if G.labels[v]! == 0 then
       (incoming == 1 && children.length == 2) || (incoming ≥ 2 && children.length == 1)
     else incoming == 1 && children.isEmpty)
  let leaves := G.labels.toList.filter (· != 0)
  N == G.labels.size && degrees && leaves.length == atoms.length && atoms.all leaves.contains

/-- A switching records the kept parent of each reticulation. -/
def switchings (G : Network) : List (List (Nat × Nat)) :=
  (List.range G.children.size).foldr (fun v choices =>
    let incoming := parents G v
    if incoming.length ≤ 1 then choices else
      incoming.flatMap fun u => choices.map fun sw => (v, u) :: sw) [[]]

def clusterRows (G : Network) (choice : List (Nat × Nat)) : List (Nat × Cluster) :=
  (List.range G.children.size).reverse.foldl (fun known u =>
    let cluster := G.children[u]!.foldl (fun fromChildren v =>
      if (choice.lookup v).getD u == u then
        fromChildren ||| (known.lookup v).getD 0
      else fromChildren) G.labels[u]!
    (u, cluster) :: known) []

def covers (G : Network) (clusters : List Cluster) : Bool :=
  let displayed := (switchings G).flatMap fun sw => (clusterRows G sw).tail.map Prod.snd
  clusters.all displayed.contains

def reticulationNumber (G : Network) : Nat :=
  (List.range G.children.size).foldl (fun total v => total + ((parents G v).length - 1)) 0

def neighbors (G : Network) (v : Nat) : List Nat :=
  G.children[v]! ++ parents G v

def internalVertices (G : Network) : List Nat :=
  (List.range G.children.size).filter fun v => G.labels[v]! == 0

def growConnected (G : Network) (alive seen : List Nat) : List Nat :=
  alive.filter fun v => seen.contains v || (neighbors G v).any seen.contains

def internalDeletionChecks (G : Network) : Bool :=
  let core := internalVertices G
  let rounds := List.range core.length
  core.all fun cut =>
    let alive := core.erase cut
    match alive with
    | [] => false
    | start :: _ => rounds.foldl (fun seen _ => growConnected G alive seen) [start] == alive

def figureNetwork : Network := {
  children := #[
    [1, 2], [3, 4], [5, 6], [7, 17], [8, 9], [10, 18], [11, 12], [], [],
    [13, 15], [], [], [14, 15], [], [], [16], [17, 18], [19], [20], [], []
  ]
  labels := #[0, 0, 0, 0, 0, 0, 0, 128, 64, 0, 2, 8, 0, 32, 4, 0, 0, 0, 0, 16, 1]
}

def properTraceNetwork : Network := {
  children := #[
    [1, 2], [3, 15], [4, 16], [5, 6], [7, 8], [9, 14], [10, 11], [12, 13],
    [14, 15], [], [], [16, 18], [], [17, 18], [19], [20], [21], [], [22], [], [], [], []
  ]
  labels := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 64, 0, 8, 0, 0, 0, 0, 4, 0, 16, 128, 2, 1]
}

section

open Finset

/-- Active blocks and required clusters, encoded as masks on the original taxa. -/
structure State where
  blocks : List Cluster
  need : List Cluster
  forceDummy : Bool := false
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

def initial : State := ⟨atoms, wanted, false⟩

def below (a b : Cluster) : Bool := a &&& b == a
def proper (a b : Cluster) : Bool := a != b && below a b

def subsets : List Cluster → List Cluster
  | [] => [0]
  | a :: t => let old := subsets t
              old ++ old.map (fun b => a ||| b)

def support (blocks : List Cluster) : Cluster := blocks.foldl Nat.lor 0

def isST (need : List Cluster) (s : Cluster) : Bool :=
  need.all (compatible s) && laminar (need.map fun c => c &&& s)

def groups (small : Bool) (need blocks : List Cluster) : List Cluster :=
  if blocks.length ≤ 1 then blocks
  else
    let full := support blocks
    let ok := (subsets blocks).filter fun s =>
      s != 0 && (!small || s != full) && isST need s
    ok.filter fun s => !ok.any (proper s)

def project (need blocks : List Cluster) : List Cluster :=
  need.filter fun c => !blocks.any (proper c)

/-- The skip flag permits postponing the collapse before a dummy removal. -/
structure Policy where
  small : Bool
  skip : Bool
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

structure Deletion where
  x : Cluster
  later : State
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

def choices (p : Policy) (k : Nat) (s : State) : List Deletion :=
  let idle : Deletion := ⟨0, {s with forceDummy := false}⟩
  if s.forceDummy then
    if k == 0 then [idle] else
    let gs := groups p.small s.need s.blocks
    [idle, ⟨0,gs,project s.need gs,false⟩]
  else
  idle :: s.blocks.flatMap fun x =>
    let kept := s.blocks.erase x
    if kept.isEmpty then [] else
    let before := restrict s.need (support kept)
    if k == 0 then [⟨x, kept, before, false⟩] else
    let gs := groups p.small before kept
    let standard : Deletion := ⟨x, gs, project before gs, false⟩
    if p.skip && !gs.all kept.contains then [standard, ⟨x, kept, before, true⟩] else [standard]

def basePossible (s : State) : Bool :=
  !s.forceDummy && !s.blocks.isEmpty && laminar s.need

def inward (p : Policy) : Nat → State → List (List Cluster)
  | 0, s => if basePossible s then [[]] else []
  | k+1, s => (choices p k s).flatMap fun d => (inward p k d.later).map (d.x :: ·)

end

section

open Finset

/-- One record per edge of a switched network. The path is the bit set of
retained edges from the stem to the tail. A switched-off edge has no clade. -/
structure Position where
  path : Nat
  clade : Cluster
  deriving DecidableEq, Repr, BEq, Inhabited

abbrev Row := List Position

structure Profile where
  tags : List Cluster
  rows : List Row
  deriving DecidableEq, Repr, BEq, Inhabited

def mark (x : Nat) : Nat := 1 <<< x

def present (mask i : Nat) : Bool := mask &&& mark i != 0

def marks (xs : List Nat) : Nat :=
  xs.foldl (fun m x => m ||| mark x) 0

def clades (s : State) : List Cluster :=
  (s.blocks ++ s.need ++ [support s.blocks]).eraseDups

def treeRow (cs : List Cluster) (size stem : Nat) : Row :=
  cs.map fun c =>
    let path := cs.zipIdx.foldl (fun p z =>
      if proper c z.1 then p ||| mark (size + z.2) else p) stem
    ⟨path,c⟩

def tagsFor (s : State) (cs : List Cluster) : List Cluster :=
  cs.map fun c => if s.blocks.contains c then c else 0

def seed (s : State) : Profile :=
  let cs := clades s
  ⟨tagsFor s cs, [treeRow cs 0 0]⟩

/-- Replace the terminal marked by a merged block with its strict hierarchy. -/
def graft (g : Cluster) (s : State) (p : Profile) : Profile :=
  let edge := p.tags.idxOf g
  let cs := (clades s).erase g
  ⟨(p.tags.set edge 0) ++ tagsFor s cs, p.rows.map fun r =>
    r ++ treeRow cs p.tags.length (r[edge]!.path ||| mark edge)⟩

def localTree (s : State) (g : Cluster) : State :=
  ⟨s.blocks.filter (fun a => below a g), restrict s.need g, false⟩

def expansion (s : State) (d : Deletion) (p : Profile) : Profile :=
  d.later.blocks.foldl (fun t g =>
    if s.blocks.contains g then t else graft g (localTree s g) t) p

def extend (path i j a b : Nat) : Nat :=
  let throughI := if present path i then mark a else 0
  let throughJ := if present path j then mark b else 0
  path ||| throughI ||| throughJ

def carry (path i : Nat) (c x : Cluster) : Cluster :=
  if present path i then c ||| x else c

/-- Lower pieces retain their edge indices. Append the two upper pieces, the
two reticulation inputs and the pendant edge in that order. -/
def attachRow (x : Cluster) (i j : Nat) (second : Bool) (r : Row) : Row :=
  let a := r.length
  let b := a+1
  let u := r[i]!
  let v := r[j]!
  let path := if second then v.path else u.path
  let lower := r.mapIdx fun z e =>
    let up := extend e.path i j a b
    let p := (if z == i then up ||| mark a else up)
    ⟨(if z == j then p ||| mark b else p), carry path z e.clade x⟩
  let pa := extend u.path i j a b
  let pb := if i == j then pa ||| mark a else extend v.path i j a b
  let xa := if second then 0 else x
  let xb := if second then x else 0
  let aa := (carry path i u.clade x) ||| (if i == j then x else xa)
  let bb := (carry path j v.clade x) ||| xb
  let la := pa ||| mark a
  let lb := pb ||| mark b
  let pt := if second then lb ||| mark (a+3) else la ||| mark (a+2)
  lower ++ [⟨pa,aa⟩,⟨pb,bb⟩,⟨la,xa⟩,⟨lb,xb⟩,⟨pt,x⟩]

def attach (p : Profile) (x : Cluster) (i j : Nat) : Profile :=
  ⟨p.tags ++ [0,0,0,0,x],
   p.rows.flatMap fun r => [attachRow x i j false r, attachRow x i j true r]⟩

def rowMask (r : Row) : Nat := marks (r.map Position.clade)

def maskOf (p : Profile) : Nat :=
  p.rows.foldl (fun m r => m ||| rowMask r) 0

end

section

open Finset

/-- One fixed choice of the incoming edge for x, over an old switching. -/
def insertMask (x : Cluster) (i : Nat) (r : Row) : Nat :=
  let z := r[i]!
  let moved := r.mapIdx fun j a => carry z.path j a.clade x
  marks (0 :: x :: (z.clade ||| x) :: moved)

def profileAt (p : Profile) (x : Cluster) (i : Nat) : Nat :=
  p.rows.foldl (fun m r => m ||| insertMask x i r) 0

def coversPair (required u v : Nat) : Bool := below required (u ||| v)

def allowed (p : Profile) (x : Cluster) (required : Nat) : List (Nat × Nat) :=
  let positions := (List.range p.tags.length).map fun i => (i, profileAt p x i)
  positions.flatMap fun u =>
    (positions.drop u.1).filterMap fun v =>
      if coversPair required u.2 v.2 then some (u.1,v.1) else none

def restore (s : State) (d : Deletion) (p : Profile) : List Profile :=
  let base := expansion s d p
  (allowed base d.x (marks s.need)).map fun ij => attach base d.x ij.1 ij.2

def flexible (k : Nat) (s : State) : List Deletion :=
  (choices ⟨true,true⟩ k s ++ choices ⟨false,true⟩ k s).eraseDups

def search (transition : Nat → State → List Deletion) : Nat → State → List Profile
  | 0, s => if basePossible s then [seed s] else []
  | k+1, s => (transition k s).flatMap fun d =>
    (search transition k d.later).flatMap (restore s d)

end

section

open Finset

abbrev Arc := Nat × Nat

structure Diagram where
  size : Nat
  edges : List Arc
  tags : List Cluster
  deriving DecidableEq, Inhabited, Repr

/-- The least strict superset in a hierarchy is the parent. -/
def treeEdges (cs : List Cluster) (size top : Nat) : List Arc :=
  cs.mapIdx fun j c =>
    let parents := cs.filter (proper c)
    let u := match parents with
      | [] => top
      | p :: ps => size + cs.idxOf (ps.foldl min p)
    (u, size+j)

def seedDiagram (s : State) : Diagram :=
  let cs := clades s
  ⟨cs.length + 1, treeEdges cs 0 cs.length, tagsFor s cs⟩

def graftDiagram (g : Cluster) (s : State) (p : Diagram) : Diagram :=
  let edge := p.tags.idxOf g
  let cs := (clades s).erase g
  let top := p.edges[edge]!.2
  ⟨p.size + cs.length, p.edges ++ treeEdges cs p.size top,
    (p.tags.set edge 0) ++ tagsFor s cs⟩

def expandDiagram (s : State) (d : Deletion) (p : Diagram) : Diagram :=
  d.later.blocks.foldl (fun t g =>
    if s.blocks.contains g then t else graftDiagram g (localTree s g) t) p

def hang (p : Diagram) (x : Cluster) (i j : Nat) : Diagram :=
  let a := p.size
  let b := a+1
  let r := a+2
  let l := a+3
  let u := p.edges[i]!
  let v := p.edges[j]!
  let lower := (p.edges.set i (a,u.2)).set j (b,v.2)
  let top := if i == j then a else v.1
  ⟨p.size+4, lower ++ [(u.1,a),(top,b),(a,r),(b,r),(r,l)], p.tags ++ [0,0,0,0,x]⟩

inductive RawCass (p : Policy) : Nat → State → Profile → Diagram → Prop
  | tree {s : State} (possible : basePossible s = true) : RawCass p 0 s (seed s) (seedDiagram s)
  | grow {k : Nat} {s : State} (d : Deletion) {q : Profile} {g : Diagram} (i j : Nat)
      (choice : d ∈ choices p k s) (smaller : RawCass p k d.later q g)
      (covers : (i,j) ∈ allowed (expansion s d q) d.x (marks s.need)) :
      RawCass p (k+1) s (attach (expansion s d q) d.x i j)
        (hang (expandDiagram s d g) d.x i j)

/-- Drop the stem vertex and renumber the remaining vertices in the specified order. -/
def clean (g : Diagram) (order : List Nat) : Network :=
  let rows := order.map fun u => (g.edges.filterMap fun e =>
    if e.1 == u then some (order.idxOf e.2) else none)
  let names := order.map fun v => (g.edges.zip g.tags).foldl
    (fun name t => if t.1.2 == v then t.2 else name) 0
  ⟨rows.toArray,names.toArray⟩

def cleanCheck (g : Diagram) (stem : Nat) (order : List Nat) : Bool :=
  let incoming := g.edges.filter fun e => e.2 == stem
  let outgoing := g.edges.filter fun e => e.1 == stem
  incoming.isEmpty && outgoing.length == 1 && stem < g.size &&
    order.length + 1 == g.size && order.eraseDups == order &&
    order.all (fun v => v < g.size && v != stem) &&
    g.edges.length == g.tags.length &&
    g.edges.all (fun e => e.1 < g.size && e.2 < g.size)

def finalOrder : List Nat :=
  [4,3,7,6,10,11,15,1,14,8,12,2,0,20,9,13,19,21,16,18,22,17,23]

def finalDiagram : Diagram :=
  ⟨24,[(14,0),(6,1),(15,2),(4,3),(5,4),(3,6),(4,7),(6,8),(11,8),(8,9),
       (3,10),(7,11),(10,12),(11,12),(12,13),(10,14),(7,15),(20,16),
       (15,16),(16,17),(21,18),(2,19),(14,20),(2,21),(20,22),(21,22),(22,23)],
    [64,32,0,0,0,0,0,0,0,16,0,0,0,0,128,0,0,0,0,2,4,8,0,0,0,0,1]⟩

def qualifying (g : Network) (k : Nat) : Prop :=
  networkChecks g = true ∧ internalDeletionChecks g = true ∧ covers g wanted = true ∧
    reticulationNumber g = k

end

section

open Finset

abbrev Taxon := Fin 8

def holds (c : Cluster) (x : Taxon) : Prop := c.testBit x.val = true

def Nested (A B : Taxon → Prop) : Prop :=
  (∀ i, A i → B i → False) ∨ (∀ i, A i → B i) ∨ (∀ i, B i → A i)

def TrivialSide (A : Taxon → Prop) : Prop :=
  (∃ x, ∀ i, A i → i = x) ∨ (∀ i, A i)

/-- In a topological numbering, the incoming neighbours within a set of vertices. -/
abbrev Digraph := Nat → Finset Nat

def incoming (G : Digraph) (S : Finset Nat) (v : Nat) : Finset Nat :=
  (G v).filter fun u => u ∈ S ∧ u < v

def Anc (f : Nat → Nat) (u v : Nat) : Prop := ∃ n, f^[n] v = u

structure Switching (G : Digraph) (S : Finset Nat) (r : Nat) (f : Nat → Nat) : Prop where
  down : ∀ v, f v ≤ v
  choose : ∀ v ∈ S, v ≠ r → f v ∈ incoming G S v

/-- Labels may occupy arbitrary vertices. This includes the maps induced by cutting off a side. -/
structure Represents (G : Digraph) (S : Finset Nat) (r : Nat) (L : Taxon → Nat) : Prop where
  root : r ∈ S
  least : ∀ v ∈ S, r ≤ v
  labels : ∀ i, L i ∈ S
  showCluster : ∀ c ∈ wanted, ∃ f u, Switching G S r f ∧ u ∈ S ∧
    ∀ i, holds c i ↔ Anc f u (L i)

/-- Removing z disconnects B from the rest, with r on the opposite side or equal to z. -/
structure Cut (G : Digraph) (S : Finset Nat) (r z : Nat) (B : Finset Nat) : Prop where
  sub : B ⊆ S
  side : B.Nonempty
  other : ∃ v ∈ S, v ∉ B ∧ v ≠ z
  hinge : z ∈ S
  out : z ∉ B
  protectedRoot : r ∉ B
  separated : ∀ v ∈ B, ∀ u ∈ S, u ∉ B → u ≠ z →
    u ∉ incoming G S v ∧ v ∉ incoming G S u

/-- On a connected induced graph this is the absence of a cut vertex. -/
def Block (G : Digraph) (S : Finset Nat) (r : Nat) : Prop := ¬∃ z B, Cut G S r z B

def LevelAtMost (G : Digraph) (V : Finset Nat) (k : Nat) : Prop :=
  ∀ S ⊆ V, ∀ r ∈ S, Block G S r → (∑ v ∈ S, (incoming G S v).card) ≤ S.card - 1 + k

def numberedFigure : Digraph := fun v => (parents figureNetwork v).toFinset

def figureLeaves (i : Taxon) : Nat := ([20,10,14,11,19,13,8,7] : List Nat)[i.val]!

end

section

open Finset

def published : List (List Cluster) :=
  [[12,14,96,17,113,241], [5,13,15,96,144,240],
    [96,224,12,17,29,31], [48,112,240,12,3,15]]

def numbered (N : Network) : Digraph := fun v => (parents N v).toFinset

def core (N : Network) : Finset Nat := (internalVertices N).toFinset

def labelsAt (N : Network) (L : Taxon → Nat) : Prop :=
  ∀ i : Fin 8, N.labels[L i]! = 2 ^ i.val

def outNetwork := clean finalDiagram finalOrder

def outLeaves (i : Taxon) : Nat := ([22,21,19,16,14,7,12,15] : List Nat)[i.val]!

def fullCertificate (N : Network) (L : Taxon → Nat) (k : Nat) : Prop :=
  networkChecks N = true ∧ labelsAt N L ∧ Represents (numbered N) (range N.children.size) 0 L ∧
    LevelAtMost (numbered N) (range N.children.size) k ∧
    ¬LevelAtMost (numbered N) (range N.children.size) (k-1) ∧ Block (numbered N) (core N) 0 ∧
    qualifying N k

end

section

open Finset

def SameSlots (q : Profile) (g : Diagram) : Prop :=
  q.tags = g.tags ∧ q.tags.length = g.edges.length ∧
  ∀ r ∈ q.rows, r.length = q.tags.length

def Displays (q : Profile) (need : List Cluster) : Prop :=
  ∀ c ∈ need, ∃ r ∈ q.rows, ∃ e ∈ r, e.clade = c

/-- Recursion with pairs of actual edges and the coverage test on the resulting rows. -/
inductive CassRun (p : Policy) : Nat → State → Profile → Diagram → Prop
  | tree {s : State} (possible : basePossible s = true) : CassRun p 0 s (seed s) (seedDiagram s)
  | grow {k : Nat} {s : State} (d : Deletion) {q : Profile} {g : Diagram} (i j : Nat)
      (choice : d ∈ choices p k s) (smaller : CassRun p k d.later q g)
      (ordered : i ≤ j) (valid : j < (expandDiagram s d g).edges.length)
      (covers : Displays (attach (expansion s d q) d.x i j) s.need) :
      CassRun p (k+1) s (attach (expansion s d q) d.x i j)
        (hang (expandDiagram s d g) d.x i j)

def skipped : Deletion :=
  ⟨1,⟨[2,4,8,16,32,64,128],[2,14,12,240,144,96,30,4,28,224,112,48],false⟩⟩

/-- Delete an unlabelled terminal, then suppress its parent. -/
def trim (g : Diagram) (leaf parent child : Nat) : Diagram :=
  let keep := (g.edges.zip g.tags).filter fun e => e.1.1 != parent && e.1.2 != leaf
  ⟨g.size, keep.map (fun e => (e.1.1, if e.1.2 == parent then child else e.1.2)), keep.map Prod.snd⟩

def trimCheck (g : Diagram) (leaf parent child : Nat) : Bool :=
  [leaf,parent,child].eraseDups == [leaf,parent,child] && g.edges.length == g.tags.length &&
  (g.edges.filter (fun e => e.1 == leaf)).isEmpty &&
  (g.edges.filter (fun e => e.2 == leaf)) == [(parent,leaf)] &&
  (g.edges.filter (fun e => e.2 == parent)).length == 1 &&
  (g.edges.filter (fun e => e.1 == parent)) == [(parent,leaf),(parent,child)] &&
  (g.edges.zip g.tags).all (fun e => e.1.2 != leaf || e.2 == 0)

/-- Renumber the surviving graph, with children ordered by their vertex indices. -/
def canonical (g : Diagram) (order : List Nat) : Network :=
  let N := clean g order
  ⟨(N.children.toList.map (fun row => match row with
    | [a,b] => [min a b, max a b]
    | _ => row)).toArray,N.labels⟩

def relaxedOrder : List Nat :=
  [10,8,6,16,9,20,7,5,4,13,0,2,12,3,1,14,17,18,22,19,23]

def skipWitness (p : Policy) : Prop :=
  ∃ q g i j, CassRun p 2 skipped.later q g ∧ i < j ∧ j < g.edges.length ∧
    Displays (attach q 1 i j) initial.need ∧
    let raw := hang g 1 i j
    trimCheck raw 15 21 22 = true ∧
    let net := trim raw 15 21 22
    cleanCheck net 11 (15 :: 21 :: relaxedOrder) = true ∧
    net.edges.all (fun e => e.1 != 15 && e.1 != 21 && e.2 != 15 && e.2 != 21) = true ∧
    (canonical net relaxedOrder).children = figureNetwork.children ∧
    (canonical net relaxedOrder).labels = figureNetwork.labels

def shape (s : State) : Bool :=
  let g := support s.blocks
  !s.blocks.isEmpty && s.blocks.eraseDups == s.blocks &&
  s.blocks.all (fun a => a != 0 &&
    s.blocks.all (fun b => a == b || a &&& b == 0) &&
    s.need.all (fun c => a &&& c == 0 || below a c)) &&
  s.need.all (fun c => c != 0 && below c g) &&
  (!laminar s.need || (clades s).length + 1 == 2 * s.blocks.length)

/-- Test exact expansion as a union of the quotient hierarchy and the local trees. -/
def quotientCheck (s : State) (gs : List Cluster) : Bool :=
  let compressed : State := ⟨gs, project s.need gs, false⟩
  let localClades := gs.flatMap (fun g => clades (localTree s g))
  let rebuilt := clades compressed ++ localClades
  shape compressed && support gs == support s.blocks &&
    s.blocks.all (fun a => gs.any (fun g => below a g)) &&
    gs.all (fun g => shape (localTree s g) && laminar (localTree s g).need) &&
    laminar s.need == laminar compressed.need &&
    (!laminar s.need ||
      ((clades s).all rebuilt.contains && rebuilt.all (clades s).contains))

def hierarchyChecks : Nat → State → Bool
  | 0, s => shape s
  | k+1, s => shape s && (flexible k s).all fun d =>
    let remain := s.blocks.erase d.x
    let reduced : State := ⟨remain,restrict s.need (support remain),false⟩
    quotientCheck reduced d.later.blocks &&
      (k != 0 || [true,false].all fun small =>
        quotientCheck reduced (groups small reduced.need remain)) &&
      hierarchyChecks k d.later

end

section

open Finset

def binaryInput (forks : List (List Nat)) : Network :=
  ⟨(forks ++ List.replicate 8 []).toArray, (List.replicate 7 0 ++ atoms).toArray⟩

def one := binaryInput [[1,2],[3,4],[5,6],[7,8],[9,10],[11,14],[12,13]]
def two := binaryInput [[1,2],[8,3],[14,4],[11,5],[12,13],[10,6],[7,9]]
def three := binaryInput [[1,2],[14,3],[8,4],[7,5],[9,10],[13,6],[11,12]]

def inputFor (N : Network) (t : List Cluster) : Prop :=
  networkChecks N = true ∧ reticulationNumber N = 0 ∧
    ((clusterRows N []).map Prod.snd).Perm (taxa :: atoms ++ t)

def labelledInputs : Prop :=
  inputFor one firstTree ∧ inputFor two secondTree ∧ inputFor three thirdTree ∧
    ¬firstTree.Perm secondTree ∧ ¬firstTree.Perm thirdTree ∧ ¬secondTree.Perm thirdTree

/-- Separating input on its complete taxon set, with one incompatibility component. -/
def singleComponent : Prop :=
  (∀ c ∈ wanted, Relation.ReflTransGen incompatibilityStep 3 c) ∧
    wanted.foldl Nat.lor 0 = taxa ∧
    ∀ D, (∀ a ∈ wanted, Nested D (holds a)) → TrivialSide D

end

open Finset
set_option warningAsError false

theorem three_binary_inputs :
    firstTree.length = 6 ∧ secondTree.length = 6 ∧ thirdTree.length = 6 ∧
    firstTree.Nodup ∧ secondTree.Nodup ∧ thirdTree.Nodup ∧
    firstTree ≠ secondTree ∧ secondTree ≠ thirdTree ∧ firstTree ≠ thirdTree ∧
    laminar (taxa :: atoms ++ firstTree) = true ∧
    laminar (taxa :: atoms ++ secondTree) = true ∧
    laminar (taxa :: atoms ++ thirdTree) = true ∧
    wanted.length = 16 := by
  sorry

theorem proper_inputs : ∀ a ∈ wanted, a < 256 ∧
    (∃ i j : Taxon, i ≠ j ∧ holds a i ∧ holds a j) ∧ ∃ i, ¬holds a i := by
  sorry

theorem published_comparison :
    17 ∉ wanted ∧ published.flatten.eraseDups.Perm (17 :: wanted) ∧
    covers figureNetwork (17 :: wanted) = true := by
  sorry

theorem input_trees : labelledInputs := by
  sorry

theorem separating_input (a : Fin 256) (nontrivial : a.val ∉ 0 :: taxa :: atoms) :
    ∃ b ∈ wanted, compatible a.val b = false := by
  sorry

theorem connected_input :
    (List.range wanted.length).foldl (fun seen _ => nearby seen) [3] = wanted ∧
    wanted.foldl Nat.lor 0 = taxa := by
  sorry

theorem incompatibility_paths (c : Cluster) (hc : c ∈ wanted) :
    Relation.ReflTransGen incompatibilityStep 3 c := by
  sorry

theorem single_tangled_component :
    (∀ c ∈ wanted, Relation.ReflTransGen incompatibilityStep 3 c) ∧
    wanted.foldl Nat.lor 0 = taxa ∧
    (∀ D, (∀ a ∈ wanted, Nested D (holds a)) → TrivialSide D) := by
  sorry

theorem leaf_deletion_triple :
    ∀ x : Fin 8, let family := restrict wanted (taxa - 2 ^ x.val)
      let (a, b, c) := deletionTriple x
      a ∈ family ∧ b ∈ family ∧ c ∈ family ∧
      compatible a b = false ∧ compatible a c = false ∧ compatible b c = false := by
  sorry

theorem representing_block {G : Digraph} {S : Finset Nat} {r : Nat} {L : Taxon → Nat}
    (hs : Represents G S r L) :
    ∃ T ⊆ S, ∃ a M, Represents G T a M ∧ Block G T a := by
  sorry

theorem at_least_three {G : Digraph} {S : Finset Nat} {r : Nat} {L : Taxon → Nat}
    (hs : Represents G S r L) :
    S.card - 1 + 3 ≤ ∑ v ∈ S, (incoming G S v).card := by
  sorry

theorem level_lower_bound (G : Digraph) (S : Finset Nat) (r : Nat) (L : Taxon → Nat)
    (k : Nat) (hs : Represents G S r L) (level : LevelAtMost G S k) : 3 ≤ k := by
  sorry

theorem representing_level_three_witness :
    networkChecks figureNetwork = true ∧ covers figureNetwork wanted = true ∧
    internalDeletionChecks figureNetwork = true ∧ reticulationNumber figureNetwork = 3 := by
  sorry

theorem figure_certificate : fullCertificate figureNetwork figureLeaves 3 := by
  sorry

theorem optimal_level_is_three :
    fullCertificate figureNetwork figureLeaves 3 ∧
    ∀ G S r L, Represents G S r L → ¬LevelAtMost G S 2 := by
  sorry

theorem exact_hierarchies :
    ∀ k : Fin 4, hierarchyChecks k.val initial = true := by
  sorry

theorem row_consistency (r : Row) (x i j : Nat) (side : Bool)
    (hi : i < r.length) (hj : j < r.length) :
    rowMask (attachRow x i j side r) = insertMask x (if side then j else i) r := by
  sorry

theorem pair_mask (p : Profile) (x i j : Nat)
    (rows : ∀ r ∈ p.rows, r.length = p.tags.length)
    (hi : i < p.tags.length) (hj : j < p.tags.length) :
    maskOf (attach p x i j) = profileAt p x i ||| profileAt p x j := by
  sorry

theorem allowed_rows (p : Profile) (x : Cluster) (need : List Cluster) (i j : Nat)
    (rows : ∀ r ∈ p.rows, r.length = p.tags.length) :
    (i,j) ∈ allowed p x (marks need) ↔ i ≤ j ∧ j < p.tags.length ∧
      ∀ c ∈ need, ∃ r ∈ (attach p x i j).rows, ∃ e ∈ r, e.clade = c := by
  sorry

theorem slots_of_raw {p : Policy} {k : Nat} {s : State} {q : Profile} {g : Diagram}
    (h : RawCass p k s q g) : SameSlots q g := by
  sorry

theorem raw_iff_run {p : Policy} {k : Nat} {s : State} {q : Profile} {g : Diagram} :
    RawCass p k s q g ↔ CassRun p k s q g := by
  sorry

theorem search_iff {p : Policy} {k : Nat} {s : State} {q : Profile} :
    q ∈ search (choices p) k s ↔ ∃ g, CassRun p k s q g := by
  sorry

theorem flexible_exhaustion {k : Nat} (h : k ≤ 3) : search flexible k initial = [] := by
  sorry

theorem cass_has_no_raw_candidate_through_three (p : Policy) {k : Nat} (bound : k ≤ 3) :
    ¬∃ q g, RawCass p k initial q g := by
  sorry

theorem cass_can_return_level_four (p : Policy) :
    (∃ q, RawCass p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧
    qualifying (clean finalDiagram finalOrder) 4 := by
  sorry

theorem representing_level_four_witness :
    networkChecks properTraceNetwork = true ∧ covers properTraceNetwork wanted = true ∧
    internalDeletionChecks properTraceNetwork = true ∧ reticulationNumber properTraceNetwork = 4 := by
  sorry

theorem output_certificate : fullCertificate outNetwork outLeaves 4 := by
  sorry

theorem first_success_at_four (p : Policy) :
    (∀ k ≤ 3, ¬∃ q g, RawCass p k initial q g) ∧
    (∃ q, RawCass p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧ fullCertificate outNetwork outLeaves 4 := by
  sorry

theorem minimum_budget (p : Policy) :
    (∀ k ≤ 3, ¬∃ q g, CassRun p k initial q g) ∧
    (∃ q, CassRun p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧ fullCertificate outNetwork outLeaves 4 := by
  sorry

theorem one_skip :
    (∀ p, skipped ∉ choices p 2 initial) ∧
    (∀ small, skipWitness ⟨small,true⟩) := by
  sorry

theorem three_tree_gap (p : Policy) :
    labelledInputs ∧ singleComponent ∧
    (∀ k : Fin 4, hierarchyChecks k.val initial = true) ∧
    fullCertificate figureNetwork figureLeaves 3 ∧
    (∀ G S r L, Represents G S r L → ¬LevelAtMost G S 2) ∧
    (∀ k, (∃ q g, CassRun p k initial q g) → 4 ≤ k) ∧
    (∃ q, CassRun p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧ fullCertificate outNetwork outLeaves 4 := by
  sorry

end CassThreeTrees
