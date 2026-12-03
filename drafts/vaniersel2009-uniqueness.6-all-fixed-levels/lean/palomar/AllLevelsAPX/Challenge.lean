module
public import Mathlib
public section
-- BEGIN SHARED DEFINITIONS
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

structure Graph where
  V : Finset ℕ
  root : ℕ
  arcs : List (ℕ × ℕ)

def Graph.rel (g : Graph) (a b : ℕ) := (a,b) ∈ g.arcs
def Graph.indeg (g : Graph) (v : ℕ) := (g.arcs.filter (fun e => e.2 == v)).length
def Graph.outdeg (g : Graph) (v : ℕ) := (g.arcs.filter (fun e => e.1 == v)).length
def Graph.anc (g : Graph) := Relation.ReflTransGen g.rel

def rooted (g : Graph) : Prop :=
  g.root ∈ g.V ∧ g.indeg g.root = 0 ∧ g.outdeg g.root = 2 ∧
  (∀ e ∈ g.arcs, e.1 ∈ g.V ∧ e.2 ∈ g.V) ∧
  (∀ v ∈ g.V, g.anc g.root v) ∧
  (∀ v ∈ g.V, ¬Relation.TransGen g.rel v v)

def connectedOn (g : Graph) (C : Finset ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen
    (fun a b => a ∈ C ∧ b ∈ C ∧ (g.rel a b ∨ g.rel b a)) u v

def block (g : Graph) (C : Finset ℕ) : Prop :=
  3 ≤ C.card ∧ C ⊆ g.V ∧ connectedOn g C ∧ ∀ v ∈ C, connectedOn g (C.erase v)

def levelAtMost (g : Graph) (k : ℕ) : Prop :=
  ∀ C, block g C → (C.filter (fun v => g.indeg v = 2)).card ≤ k

def reduced (g : Graph) : Prop :=
  ∀ C, block g C → (∀ D, block g D → C ⊆ D → D = C) →
    3 ≤ (g.arcs.filter (fun e => decide (e.1 ∈ C ∧ e.2 ∉ C))).length

structure Network extends Graph where
  leaf : ℕ → ℕ

def Valid (N : Network) (n k : ℕ) : Prop :=
  let G := N.toGraph
  rooted G ∧ G.arcs.Nodup ∧ reduced G ∧ levelAtMost G k ∧
    Set.InjOn N.leaf (↑(range n) : Set ℕ) ∧
    (range n).image N.leaf = G.V.filter (fun v => G.outdeg v = 0) ∧
    ∀ v ∈ G.V, v ≠ G.root →
      (G.indeg v = 1 ∧ (G.outdeg v = 0 ∨ G.outdeg v = 2)) ∨
      (G.indeg v = 2 ∧ G.outdeg v = 1)

abbrev Triple := ℕ × ℕ × ℕ

def profile (n : ℕ) : Finset Triple :=
  (((range n) ×ˢ ((range n) ×ˢ (range n))).filter
    (fun t => t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1))

def displayed (N : Network) (t : Triple) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S ⊆ N.arcs.toFinset ∧
    (∀ v ∈ N.V, v ≠ N.root → (S.filter (fun e => e.2 = v)).card = 1) ∧
    ∃ v ∈ N.V, let reach := Relation.ReflTransGen (fun a b => (a,b) ∈ S)
                reach v (N.leaf t.1) ∧ reach v (N.leaf t.2.1) ∧ ¬reach v (N.leaf t.2.2)

noncomputable def score (N : Network) (T : Finset Triple) := (T.filter (displayed N)).card

-- A rooted generator is a multigraph. Occurrence indices distinguish parallel edges.
structure Generator where
  arcs : List (ℕ × ℕ)
  sinks : List ℕ
  rail : ℕ

def leftNode (j : ℕ) := 3*j+1
def rightNode (j : ℕ) := 3*j+2
def sinkNode (j : ℕ) := 3*j+3

def generator (k : ℕ) : Generator :=
  if k ≤ 1 then ⟨[(0,3),(0,3)],[3],1⟩ else
    let A := [(0,leftNode 0),(0,rightNode 0)] ++ (List.range (k-1)).flatMap fun j =>
      [((leftNode j),sinkNode j), (leftNode j,if j+2 < k then leftNode (j+1) else sinkNode (k-1)),
       ((rightNode j),sinkNode j), (rightNode j,if j+2 < k then rightNode (j+1) else sinkNode (k-1))]
    ⟨A,(List.range k).map sinkNode,2+4*(k-2)+1⟩

-- Publish the marked scaffold as an actual expanded directed graph. Markers on
-- edge sides are numbered first in path order, and then each sink has one.
def markerSides (k : ℕ) : List ℕ :=
  let g := generator k
  (if k = 1 then [0] else []) ++ List.range (g.arcs.length+g.sinks.length)

def markers (k : ℕ) (side : ℕ) :=
  (List.range (markerSides k).length).filter (fun j => (markerSides k)[j]? == some side)

def frame (k : ℕ) : Network :=
  let g := generator k
  let A := markerSides k
  let offset := 6*k+10
  let port := fun m => offset+2*m
  let taxon := fun m => offset+2*m+1
  let branches := (List.range g.arcs.length).flatMap fun i =>
    let e := g.arcs[i]?.getD (0,0)
    let ms := markers k i
    let path := [e.1] ++ ms.map port ++ [e.2]
    path.zip (path.drop 1) ++ ms.map fun m => (port m,taxon m)
  let terminal := (List.range g.sinks.length).flatMap fun j =>
    (markers k (g.arcs.length+j)).map fun m => (g.sinks[j]?.getD 0,taxon m)
  let E := branches ++ terminal
  ⟨⟨(E.flatMap fun e => [e.1,e.2]).toFinset,0,E⟩,taxon⟩
def slotX (k : ℕ) := (markerSides k).length-1
def slotZ (k : ℕ) := ((markers k (generator k).rail).head?).getD 0
noncomputable def pattern (k : ℕ) :=
  (profile (markerSides k).length).filter (displayed (frame k))
def query (a b c : ℕ) : Triple := (min a b,max a b,c)

-- Taxa are numbered densely in each target by sorting the constructed support.
-- A local group and a link replica receive disjoint gadget identifiers.
def vertex (a : ℕ) := 3*a
def masterX (i : ℕ) := 3*(2*i)+1
def masterZ (i : ℕ) := 3*(2*i+1)+1
def privateTaxon (g s : ℕ) := 3*Nat.pair g s+2

noncomputable def guards (k g x z : ℕ) : Finset Triple :=
  let tag := fun a => if a = slotX k then x else if a = slotZ k then z else privateTaxon g a
  (pattern k).image (fun t => query (tag t.1) (tag t.2.1) (tag t.2.2))
noncomputable def localGroup (k index anchor u v : ℕ) : Finset Triple :=
  let x := masterX anchor
  guards k index x (masterZ anchor) ∪ guards k index x (vertex u) ∪ guards k index x (vertex v)
noncomputable def linkGroup (k g i j : ℕ) : Finset Triple :=
  guards k g (masterX i) (masterZ i) ∪ guards k g (masterX i) (masterZ j) ∪
      guards k g (masterX j) (masterZ j)
noncomputable def localSize (k : ℕ) := (localGroup k 0 0 0 1).card
noncomputable def linkSize (k : ℕ) := (linkGroup k 0 0 1).card

structure Digraph where
  n : ℕ
  A : List (ℕ × ℕ)

def Digraph.valid (D : Digraph) :=
  D.A ≠ [] ∧ D.A.Nodup ∧ ∀ e ∈ D.A, e.1 < D.n ∧ e.2 < D.n ∧ e.1 ≠ e.2
def forward (D : Digraph) (rank : ℕ → ℕ) := (D.A.filter (fun e => decide (rank e.1 < rank e.2))).length
noncomputable def sourceOpt (D : Digraph) : ℕ :=
  sSup {m | ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧ forward D rank = m}
def sourceDegree (D : Digraph) (v : ℕ) := (D.A.filter (fun e => decide (e.1=v ∨ e.2=v))).length
def sideLength (m : ℕ) := Nat.sqrt (m-1)+1

def links (m : ℕ) : List (ℕ × ℕ) :=
  let l := sideLength m
  (List.range (l^2)).flatMap fun u =>
    let a := u/l
    let b := u%l
    let out := [(a+2*b,b),(a+2*b+1,b),(a,b+2*a),(a,b+2*a+1)]
    ((out.map (fun (x,y) => (u,(x%l)*l+(y%l)))).filter fun e => decide (e.1 ≠ e.2))

noncomputable def observations (k : ℕ) (D : Digraph) (bounded : Bool) : Finset Triple :=
  let m := D.A.length
  let locals := (range m).biUnion fun i =>
    let e := D.A[i]?.getD (0,0)
    let j := if bounded then i else 0
    insert (query (masterX j) (vertex e.2) (vertex e.1)) (localGroup k i j e.1 e.2)
  let E := links m
  let extra := (range E.length).biUnion fun j =>
    let e := E[j]?.getD (0,0)
    (range 5).biUnion fun h => linkGroup k (m+5*j+h) e.1 e.2
  if bounded then locals ∪ extra else locals

def support (T : Finset Triple) := T.biUnion (fun t => {t.1,t.2.1,t.2.2})
noncomputable def renumbered (T : Finset Triple) : Finset Triple :=
  let r := fun x => ((support T).filter (· < x)).card
  T.image (fun t => query (r t.1) (r t.2.1) (r t.2.2))
noncomputable def baseline (k : ℕ) (D : Digraph) (b : Bool) :=
  localSize k * D.A.length + if b then 5*linkSize k*(links D.A.length).length else 0
noncomputable def targetOpt (k : ℕ) (T : Finset Triple) : ℕ :=
  sSup {w | ∃ N : Network, Valid N (support T).card k ∧ score N (renumbered T) = w}
def occurrence (T : Finset Triple) (v : ℕ) :=
  (T.filter (fun t => decide (v=t.1 ∨ v=t.2.1 ∨ v=t.2.2))).card
def oneBlob (N : Network) : Prop :=
  ∃ B, block N.toGraph B ∧ ∀ C, block N.toGraph C → C ⊆ B

-- Positional meaning of a saturated blob, for the frame placement statement.
def maximalBlob (N : Network) (B : Finset ℕ) :=
  block N.toGraph B ∧ ∀ C, block N.toGraph C → B ⊆ C → C = B
def internalEdges (N : Network) (B : Finset ℕ) :=
  N.arcs.filter (fun e => decide (e.1 ∈ B ∧ e.2 ∈ B))
def ExitTo (N : Network) (B : Finset ℕ) (pos child taxon : ℕ) :=
  pos ∈ B ∧ child ∉ B ∧ (pos,child) ∈ N.arcs ∧ N.toGraph.anc child (N.leaf taxon)
def walks (P : List ℕ) := P.zip (P.drop 1)
def jointPlacement (k : ℕ) (N : Network) (inc : ℕ → ℕ) : Prop :=
  let g := generator k
  let J := markerSides k
  ∃ B, maximalBlob N B ∧ (internalEdges N B).length+1=B.card+k ∧
    ∃ (embed : ℕ → ℕ) (seg : ℕ → List ℕ) (p q ix : ℕ → ℕ),
    Function.Injective embed ∧
    (∀ i < g.arcs.length, ∃ u v, g.arcs[i]? = some (u,v) ∧ (seg i).Nodup ∧
      (seg i).head? = some (embed u) ∧ (seg i).getLast? = some (embed v)) ∧
    ((List.range g.arcs.length).flatMap (fun i => walks (seg i))).Perm (internalEdges N B) ∧
    Set.InjOn (fun i => (p i,q i)) (↑(range J.length) : Set ℕ) ∧
    (∀ i < J.length, ExitTo N B (p i) (q i) (inc i) ∧ ∀ a, J[i]?=some a →
      (if a < g.arcs.length then
         0 < ix i ∧ ix i+1 < (seg a).length ∧ (seg a)[ix i]? = some (p i)
       else ∃ r, g.sinks[a-g.arcs.length]? = some r ∧ p i = embed r)) ∧
    (∀ i < J.length, ∀ j < J.length, i < j → J[i]?=J[j]? → ix i < ix j)

def rename (t : Triple) (f : ℕ → ℕ) := query (f t.1) (f t.2.1) (f t.2.2)
noncomputable def realizesFrame (k : ℕ) (N : Network) (f : ℕ → ℕ) :=
  ∀ t ∈ pattern k, displayed N (rename t f)
def restrictedInjection (k n : ℕ) (f : ℕ → ℕ) :=
  Set.InjOn f (↑(range (markerSides k).length) : Set ℕ) ∧
    ∀ i < (markerSides k).length, f i < n

end AllLevelsAPX
-- END SHARED DEFINITIONS

namespace AllLevelsAPXChallenge
open Finset
open scoped Classical BigOperators
open AllLevelsAPX

/-- Lemma 1, lifting fixed frame markers and all subdivided generator edges to an original blob. -/
theorem lift_frame (k n : ℕ) (hk : 1 ≤ k) (N : Network) (hN : Valid N n k)
    (f : ℕ → ℕ) (hf : restrictedInjection k n f) (display : realizesFrame k N f) :
    jointPlacement k N f := by
  sorry

/-- Theorems 3 and 4, distinct unweighted guard and data counts. -/
theorem local_count (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    (observations k D b).card = baseline k D b + D.A.length := by
  sorry

/-- Theorems 3 and 4, additive loss at most one per failed private group. -/
theorem repair (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (N : Network) (hN : Valid N (support (observations k D b)).card k) :
    ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (observations k D b)) ≤ baseline k D b + forward D rank := by
  sorry

/-- Theorems 3 and 4, every source order attained by a single-blob network. -/
theorem canonical (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (rank : ℕ → ℕ) (hr : Set.InjOn rank (↑(range D.n) : Set ℕ)) :
    ∃ N : Network, Valid N (support (observations k D b)).card k ∧ oneBlob N ∧
      score N (renumbered (observations k D b)) = baseline k D b + forward D rank := by
  sorry

/-- Theorems 3 and 4, exact optimum for the sparse fixed-level constructions. -/
theorem affine_optimum (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    targetOpt k (observations k D b) = baseline k D b + sourceOpt D := by
  sorry

/-- Theorem 4, bounded frequency of every taxon in the expander construction. -/
theorem bounded_occurrence (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (observations k D true) t ≤ max (Δ*(localSize k+1)) (localSize k+1+40*linkSize k) := by
  sorry

/-- Corollary 5, objective bound in the two L-reductions from maximum acyclic subgraph. -/
theorem l_constants (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) :
    targetOpt k (observations k D false) ≤ (2*localSize k+1)*sourceOpt D ∧
    targetOpt k (observations k D true) ≤ (2*(localSize k+80*linkSize k)+1)*sourceOpt D := by
  sorry

end AllLevelsAPXChallenge
