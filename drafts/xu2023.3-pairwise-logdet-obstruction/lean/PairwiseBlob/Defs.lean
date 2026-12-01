module

public import Mathlib

@[expose] public section

namespace PairwiseBlob

abbrev Six := Fin 6 → ℝ
abbrev Parameters := Fin 9 → ℝ
abbrev Vertex := Fin 9
abbrev Edge := Vertex × Vertex

/-- Order of pairs: AB, AC, AD, BC, BD, CD. -/
def pairEnds : Fin 6 → Vertex × Vertex := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

/-- Vertices 0,1,2,3 are A,B,C,D. Other vertices are R,U,V,X,H. -/
def cycleEdges : Fin 9 → Edge :=
  ![(4,5),(4,6),(5,0),(5,7),(7,1),(7,8),(6,2),(6,8),(8,3)]

/-- Other vertices in the triangle graph are R,U,V,H,W. -/
def triangleEdges : Fin 9 → Edge :=
  ![(4,5),(4,6),(5,1),(6,2),(5,7),(6,7),(7,8),(8,0),(8,3)]

def edgeSet (E : Fin 9 → Edge) : Finset Edge := Finset.univ.image E

def switchedEdges (E : Fin 9 → Edge) (deleted : Fin 9) : Finset Edge :=
  (Finset.univ.erase deleted).image E

def boundary (E : Finset Edge) (S : Finset Vertex) : Finset Edge :=
  E.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)

def connectedByCuts (E : Finset Edge) : Prop :=
  ∀ S : Finset Vertex, S ≠ ∅ → S ≠ Finset.univ → 0 < (boundary E S).card

def nontrivialBridgeSide (E : Finset Edge) (S : Finset Vertex) : Prop :=
  (boundary E S).card = 1 ∧ (S.filter fun v => v.val < 4).card = 2

def indegree (E : Finset Edge) (v : Vertex) : ℕ := (E.filter fun e => e.2 = v).card

def outdegree (E : Finset Edge) (v : Vertex) : ℕ := (E.filter fun e => e.1 = v).card

/-- A finite, directly checkable binary rooted DAG certificate. -/
def binaryDAG (E : Finset Edge) (hybrid : Vertex) (rank : Vertex → ℕ) : Prop :=
  (∀ e ∈ E, rank e.1 < rank e.2) ∧
  indegree E 4 = 0 ∧ outdegree E 4 = 2 ∧
  (∀ v : Vertex, v.val < 4 → indegree E v = 1 ∧ outdegree E v = 0) ∧
  indegree E hybrid = 2 ∧ outdegree E hybrid = 1 ∧
  (∀ v : Vertex, 4 < v.val → v ≠ hybrid → indegree E v = 1 ∧ outdegree E v = 2)

def cycleRank : Vertex → ℕ := ![4,4,4,4,0,1,1,2,3]
def triangleRank : Vertex → ℕ := ![4,4,4,4,0,1,1,2,3]

def cyclePathsL : Fin 6 → List (Fin 9) :=
  ![[2,3,4],[2,0,1,6],[2,3,5,8],[4,3,0,1,6],[4,5,8],[6,1,0,3,5,8]]
def cyclePathsR : Fin 6 → List (Fin 9) :=
  ![[2,3,4],[2,0,1,6],[2,0,1,7,8],[4,3,0,1,6],[4,3,0,1,7,8],[6,7,8]]
def trianglePathsL : Fin 6 → List (Fin 9) :=
  ![[7,6,4,2],[7,6,4,0,1,3],[7,8],[2,0,1,3],[2,4,6,8],[3,1,0,4,6,8]]
def trianglePathsR : Fin 6 → List (Fin 9) :=
  ![[7,6,5,1,0,2],[7,6,5,3],[7,8],[2,0,1,3],[2,0,1,5,6,8],[3,5,6,8]]

def cycleVerticesL : Fin 6 → List Vertex :=
  ![[0,5,7,1],[0,5,4,6,2],[0,5,7,8,3],[1,7,5,4,6,2],[1,7,8,3],[2,6,4,5,7,8,3]]
def cycleVerticesR : Fin 6 → List Vertex :=
  ![[0,5,7,1],[0,5,4,6,2],[0,5,4,6,8,3],[1,7,5,4,6,2],[1,7,5,4,6,8,3],[2,6,8,3]]
def triangleVerticesL : Fin 6 → List Vertex :=
  ![[0,8,7,5,1],[0,8,7,5,4,6,2],[0,8,3],[1,5,4,6,2],[1,5,7,8,3],[2,6,4,5,7,8,3]]
def triangleVerticesR : Fin 6 → List Vertex :=
  ![[0,8,7,6,4,5,1],[0,8,7,6,2],[0,8,3],[1,5,4,6,2],[1,5,4,6,7,8,3],[2,6,7,8,3]]

def pathConsistent (E : Fin 9 → Edge) : List (Fin 9) → List Vertex → Bool
  | [], [_] => true
  | e :: es, u :: v :: vs =>
    (((E e).1 == u && (E e).2 == v) || ((E e).1 == v && (E e).2 == u)) &&
      pathConsistent E es (v :: vs)
  | _, _ => false

def goodPairPaths (E : Fin 9 → Edge) (deleted : Fin 9)
    (paths : Fin 6 → List (Fin 9)) (vertices : Fin 6 → List Vertex) : Prop :=
  ∀ i, pathConsistent E (paths i) (vertices i) = true ∧
    (vertices i).Nodup ∧ (vertices i).head? = some (pairEnds i).1 ∧
    (vertices i).getLast? = some (pairEnds i).2 ∧ deleted ∉ paths i

def pathProduct (w : Fin 9 → ℝ) (path : List (Fin 9)) : ℝ := (path.map w).prod

def pathKernel (w : Fin 9 → ℝ) (γ : ℝ)
    (left right : Fin 6 → List (Fin 9)) : Six :=
  fun i => γ * pathProduct w (left i) + (1-γ) * pathProduct w (right i)

/-- All nine edge attenuations, in the literal graph's edge order. -/
def cycleWeights (r₁ r₂ x z w a b c d : ℝ) : Fin 9 → ℝ :=
  ![r₁,r₂,a,x,b,z,c,w,d]
def triangleWeights (r₁ r₂ u v s a b c d : ℝ) : Fin 9 → ℝ :=
  ![r₁,r₂,b,c,u,v,s,a,d]

/-- The exact pair Fourier coefficients of the four-cycle DT+JC model. -/
def cycleKernel (x y z w γ a b c d : ℝ) : Six :=
  ![a*b*x, a*c*y, a*d*(γ*x*z+(1-γ)*y*w), b*c*x*y,
    b*d*(γ*z+(1-γ)*x*y*w), c*d*(γ*x*y*z+(1-γ)*w)]

def armB (k u v s γ : ℝ) : ℝ := s*(γ*u+(1-γ)*k*v)
def armC (k u v s γ : ℝ) : ℝ := s*(γ*k*u+(1-γ)*v)

def triangleReduced (k f g a b c d : ℝ) : Six :=
  ![a*b*f,a*c*g,a*d,b*c*k,b*d*f,c*d*g]

def triangleKernel (k u v s γ a b c d : ℝ) : Six :=
  triangleReduced k (armB k u v s γ) (armC k u v s γ) a b c d

/-- Quartet products AB.CD, AC.BD, AD.BC. -/
def products (K : Six) : Fin 3 → ℝ := ![K 0 * K 5, K 1 * K 4, K 2 * K 3]

def hasUniqueMinimum (v : Fin 3 → ℝ) : Prop :=
  ∃ i, ∀ j, j ≠ i → v i < v j

/-- The joint 4-by-4 JC pair matrix for a uniform root. -/
noncomputable def jcPair (z : ℝ) (i j : Fin 4) : ℝ := if i = j then (1+3*z)/16 else (1-z)/16

noncomputable def logDet (z : ℝ) : ℝ := -(3/4 : ℝ) * Real.log z

def cycleFourth (x y z w γ a b c d : ℝ) : ℝ :=
  a*b*c*d*(γ*y*z+(1-γ)*x*w)
def triangleFourth (k a b c d : ℝ) : ℝ := a*b*c*d*k

def leafVertex : Fin 4 → Vertex := ![0,1,2,3]
def cycleRootPathsL : Fin 4 → List (Fin 9) := ![[0,2],[0,3,4],[1,6],[0,3,5,8]]
def cycleRootPathsR : Fin 4 → List (Fin 9) := ![[0,2],[0,3,4],[1,6],[1,7,8]]
def triangleRootPathsL : Fin 4 → List (Fin 9) := ![[0,4,6,7],[0,2],[1,3],[0,4,6,8]]
def triangleRootPathsR : Fin 4 → List (Fin 9) := ![[1,5,6,7],[0,2],[1,3],[1,5,6,8]]
def cycleRootVerticesL : Fin 4 → List Vertex := ![[4,5,0],[4,5,7,1],[4,6,2],[4,5,7,8,3]]
def cycleRootVerticesR : Fin 4 → List Vertex := ![[4,5,0],[4,5,7,1],[4,6,2],[4,6,8,3]]
def triangleRootVerticesL : Fin 4 → List Vertex := ![[4,5,7,8,0],[4,5,1],[4,6,2],[4,5,7,8,3]]
def triangleRootVerticesR : Fin 4 → List Vertex := ![[4,6,7,8,0],[4,5,1],[4,6,2],[4,6,7,8,3]]

def goodRootPaths (E : Fin 9 → Edge) (deleted : Fin 9)
    (paths : Fin 4 → List (Fin 9)) (vertices : Fin 4 → List Vertex) : Prop :=
  ∀ i, pathConsistent E (paths i) (vertices i) = true ∧
    (vertices i).Nodup ∧ (vertices i).head? = some 4 ∧
    (vertices i).getLast? = some (leafVertex i) ∧ deleted ∉ paths i

/-- The standard JC character formula: an edge contributes iff the number of
selected descendants is odd. Here all four leaves carry the same nontrivial
Klein-four character, and the root factor is one. -/
def parityProduct (w : Fin 9 → ℝ) (paths : Fin 4 → List (Fin 9)) : ℝ :=
  ∏ e : Fin 9, if (∑ i : Fin 4, (paths i).count e) % 2 = 1 then w e else 1

def parityMixture (w : Fin 9 → ℝ) (γ : ℝ)
    (left right : Fin 4 → List (Fin 9)) : ℝ :=
  γ * parityProduct w left + (1-γ) * parityProduct w right

/-- General source parameters: k,u,v,s,gamma,a,b,c,d. -/
def admissible (θ : Parameters) : Prop := ∀ i, 0 < θ i ∧ θ i < 1

def fB (θ : Parameters) : ℝ := armB (θ 0) (θ 1) (θ 2) (θ 3) (θ 4)
def fC (θ : Parameters) : ℝ := armC (θ 0) (θ 1) (θ 2) (θ 3) (θ 4)
def fProd (θ : Parameters) : ℝ := fB θ * fC θ

/-- Strict polynomial conditions defining the open collision region. -/
def collisionRegion : Set Parameters := {θ | admissible θ ∧
  θ 0 < fProd θ ∧
  (θ 5)^2*fProd θ < θ 0 ∧
  (θ 6)^2*(fB θ)^2*(2*fProd θ-θ 0) < fProd θ ∧
  (θ 7)^2*(fC θ)^2*(2*fProd θ-θ 0) < fProd θ ∧
  4*(θ 8)^2*(2*fProd θ-θ 0) < fProd θ}

noncomputable def witness : Parameters := ![1/196,4/5,4/5,175/197,1/2,1/20,1/2,1/2,5/56]

noncomputable def shapeU (k F : ℝ) : ℝ := Real.sqrt (F/k)
noncomputable def shapeQ (k F : ℝ) : ℝ := Real.sqrt (k/(2*F-k))

/-- Common decorations, including arbitrary pendant-tree attachments. -/
def graftKernel {α : Type*} [DecidableEq α] (block : α → Fin 4)
    (attachment : α → ℝ) (within : α → α → ℝ)
    (base : Fin 4 → Fin 4 → ℝ) (i j : α) : ℝ :=
  if block i = block j then within i j
  else attachment i * attachment j * base (block i) (block j)

end PairwiseBlob
