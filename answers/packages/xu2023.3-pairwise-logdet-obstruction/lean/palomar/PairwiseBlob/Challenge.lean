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

namespace PairwiseBlobChallenge

open PairwiseBlob

theorem cycle_graph_certificate :
    binaryDAG (edgeSet cycleEdges) 8 cycleRank ∧
    connectedByCuts (edgeSet cycleEdges) ∧
    (edgeSet cycleEdges).card = 9 ∧
    (∀ S, ¬nontrivialBridgeSide (edgeSet cycleEdges) S) ∧
    connectedByCuts (switchedEdges cycleEdges 7) ∧
    connectedByCuts (switchedEdges cycleEdges 5) ∧
    (switchedEdges cycleEdges 7).card = 8 ∧
    (switchedEdges cycleEdges 5).card = 8 := by
  sorry

theorem triangle_graph_certificate :
    binaryDAG (edgeSet triangleEdges) 7 triangleRank ∧
    connectedByCuts (edgeSet triangleEdges) ∧
    (edgeSet triangleEdges).card = 9 ∧
    nontrivialBridgeSide (edgeSet triangleEdges) {0,3,8} ∧
    boundary (edgeSet triangleEdges) {0,3,8} = {(7,8)} ∧
    connectedByCuts (switchedEdges triangleEdges 5) ∧
    connectedByCuts (switchedEdges triangleEdges 4) ∧
    (switchedEdges triangleEdges 5).card = 8 ∧
    (switchedEdges triangleEdges 4).card = 8 := by
  sorry

theorem literal_path_certificates :
    goodPairPaths cycleEdges 7 cyclePathsL cycleVerticesL ∧
    goodPairPaths cycleEdges 5 cyclePathsR cycleVerticesR ∧
    goodPairPaths triangleEdges 5 trianglePathsL triangleVerticesL ∧
    goodPairPaths triangleEdges 4 trianglePathsR triangleVerticesR := by
  sorry

theorem cycle_paths_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    pathKernel (cycleWeights r₁ r₂ x z w a b c d) γ cyclePathsL cyclePathsR =
      cycleKernel x (r₁*r₂) z w γ a b c d := by
  sorry

theorem triangle_paths_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    pathKernel (triangleWeights r₁ r₂ u v s a b c d) γ trianglePathsL trianglePathsR =
      triangleKernel (r₁*r₂) u v s γ a b c d := by
  sorry

theorem literal_root_path_certificates :
    goodRootPaths cycleEdges 7 cycleRootPathsL cycleRootVerticesL ∧
    goodRootPaths cycleEdges 5 cycleRootPathsR cycleRootVerticesR ∧
    goodRootPaths triangleEdges 5 triangleRootPathsL triangleRootVerticesL ∧
    goodRootPaths triangleEdges 4 triangleRootPathsR triangleRootVerticesR := by
  sorry

theorem cycle_parity_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    parityMixture (cycleWeights r₁ r₂ x z w a b c d) γ cycleRootPathsL cycleRootPathsR =
      cycleFourth x (r₁*r₂) z w γ a b c d := by
  sorry

theorem triangle_parity_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    parityMixture (triangleWeights r₁ r₂ u v s a b c d) γ
        triangleRootPathsL triangleRootPathsR = triangleFourth (r₁*r₂) a b c d := by
  sorry

theorem balanced_collision (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleKernel q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) =
      triangleReduced k f g a b c d := by
  sorry

theorem shape_parameters (k F : ℝ) (hk : 0 < k) (hF : k < F) :
    0 < shapeU k F ∧ 0 < shapeQ k F ∧ shapeQ k F < 1 ∧
    (shapeU k F)^2*k = F ∧
    2*(shapeQ k F)^2*(shapeU k F)^2 = 1+(shapeQ k F)^2 ∧
    (shapeQ k F*shapeU k F)^2*(2*F-k) = F := by
  sorry

theorem pendant_bounds (k F f g q u a b c d : ℝ)
    (hk : 0 < k) (hF : k < F) (hf : 0 < f) (hg : 0 < g)
    (hq : 0 < q) (hu : 0 < u)
    (hu2 : u^2*k = F) (hqu2 : (q*u)^2*(2*F-k) = F)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haB : a^2*F < k)
    (hbB : b^2*f^2*(2*F-k) < F)
    (hcB : c^2*g^2*(2*F-k) < F)
    (hdB : 4*d^2*(2*F-k) < F) :
    (0 < a*u ∧ a*u < 1) ∧
    (0 < b*f/(q*u) ∧ b*f/(q*u) < 1) ∧
    (0 < c*g/(q*u) ∧ c*g/(q*u) < 1) ∧
    (0 < 2*d/(q*u) ∧ 2*d/(q*u) < 1) := by
  sorry

theorem fourth_order_gap (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleFourth q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) -
      triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  sorry

theorem cycle_product_gaps (x y z w γ a b c d : ℝ) :
    products (cycleKernel x y z w γ a b c d) 0 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*(1-γ)*x*w*(1-y^2) ∧
    products (cycleKernel x y z w γ a b c d) 1 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*γ*y*z*(1-x^2) := by
  sorry

theorem positive_cycle_unique_minimum (x y z w γ a b c d : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hz : 0 < z) (hw : 0 < w) (hγ : 0 < γ ∧ γ < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    hasUniqueMinimum (products (cycleKernel x y z w γ a b c d)) := by
  sorry

theorem triangle_no_unique_minimum (k f g a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : f*g ≤ k) :
    ¬hasUniqueMinimum (products (triangleReduced k f g a b c d)) := by
  sorry

theorem unique_minimum_permutation (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    hasUniqueMinimum (v ∘ σ) ↔ hasUniqueMinimum v := by
  sorry

theorem no_cycle_match_nonanomalous (k f g a b c d x y z w γ A B C D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : f*g ≤ k)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z) (hw : 0 < w)
    (hγ : 0 < γ ∧ γ < 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (σ : Equiv.Perm (Fin 3)) :
    products (cycleKernel x y z w γ A B C D) ∘ σ ≠
      products (triangleReduced k f g a b c d) := by
  sorry

theorem attenuate_pendants (k f g : ℝ) (hk : 0 < k) (hf : 0 < f) (hg : 0 < g)
    (hF : k < f*g) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      e^2*(f*g) < k ∧ e^2*f^2*(2*f*g-k) < f*g ∧
      e^2*g^2*(2*f*g-k) < f*g ∧ 4*e^2*(2*f*g-k) < f*g := by
  sorry

theorem pairwise_observables_equal (K L : Six) (h : K = L) :
    (∀ p i j, jcPair (K p) i j = jcPair (L p) i j) ∧
    (∀ p, logDet (K p) = logDet (L p)) := by
  sorry

theorem graft_preserves_equality {α : Type*} [DecidableEq α]
    (block : α → Fin 4) (attachment : α → ℝ) (within : α → α → ℝ)
    (K L : Fin 4 → Fin 4 → ℝ) (h : K = L) :
    graftKernel block attachment within K = graftKernel block attachment within L := by
  sorry

theorem no_decoder {D O : Type*} (x y : D) (h : x = y) (A B : O) (hne : A ≠ B) :
    ¬∃ decoder : D → O, decoder x = A ∧ decoder y = B := by
  sorry

theorem collision_region_open : IsOpen collisionRegion := by
  sorry

theorem witness_in_region : witness ∈ collisionRegion := by
  sorry

theorem open_region_collision (θ : Parameters) (hθ : θ ∈ collisionRegion) :
    ∃ q u : ℝ,
      0 < q ∧ q < 1 ∧ 0 < u ∧
      (0 < θ 5*u ∧ θ 5*u < 1) ∧
      (0 < θ 6*fB θ/(q*u) ∧ θ 6*fB θ/(q*u) < 1) ∧
      (0 < θ 7*fC θ/(q*u) ∧ θ 7*fC θ/(q*u) < 1) ∧
      (0 < 2*θ 8/(q*u) ∧ 2*θ 8/(q*u) < 1) ∧
      cycleKernel q q (1/2) (1/2) (1/2) (θ 5*u)
        (θ 6*fB θ/(q*u)) (θ 7*fC θ/(q*u)) (2*θ 8/(q*u)) =
        triangleKernel (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5) (θ 6) (θ 7) (θ 8) ∧
      cycleFourth q q (1/2) (1/2) (1/2) (θ 5*u)
        (θ 6*fB θ/(q*u)) (θ 7*fC θ/(q*u)) (2*θ 8/(q*u)) -
        triangleFourth (θ 0) (θ 5) (θ 6) (θ 7) (θ 8) =
          2*(θ 5)*(θ 6)*(θ 7)*(θ 8)*(fProd θ-θ 0) ∧
      0 < 2*(θ 5)*(θ 6)*(θ 7)*(θ 8)*(fProd θ-θ 0) := by
  sorry

theorem exact_rational_collision :
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      triangleKernel (1/196) (4/5) (4/5) (175/197) (1/2) (1/20) (1/2) (1/2) (5/56) ∧
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      ![1/112,1/112,1/224,1/784,25/1568,25/1568] ∧
    cycleFourth (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) = 1/3584 ∧
    triangleFourth (1/196) (1/20) (1/2) (1/2) (5/56) = 1/175616 := by
  sorry

end PairwiseBlobChallenge
