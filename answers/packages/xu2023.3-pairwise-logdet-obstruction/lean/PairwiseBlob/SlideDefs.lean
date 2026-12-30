module

public import PairwiseBlob.Defs

@[expose] public section

namespace PairwiseBlob

/-- Contract the stem HW, and subdivide RU at J to index both graphs by Fin 9.
The internal vertices are R,U,V,H,J. -/
def jointEdges : Fin 9 → Edge :=
  ![(4,8),(4,6),(5,1),(6,2),(5,7),(6,7),(8,5),(7,0),(7,3)]

def jointRank : Vertex → ℕ := ![4,4,4,4,0,2,1,3,1]

def jointPathsL : Fin 6 → List (Fin 9) :=
  ![[7,4,2],[7,4,6,0,1,3],[7,8],[2,6,0,1,3],[2,4,8],[3,1,0,6,4,8]]
def jointPathsR : Fin 6 → List (Fin 9) :=
  ![[7,5,1,0,6,2],[7,5,3],[7,8],[2,6,0,1,3],[2,6,0,1,5,8],[3,5,8]]
def jointVerticesL : Fin 6 → List Vertex :=
  ![[0,7,5,1],[0,7,5,8,4,6,2],[0,7,3],[1,5,8,4,6,2],[1,5,7,3],[2,6,4,8,5,7,3]]
def jointVerticesR : Fin 6 → List Vertex :=
  ![[0,7,6,4,8,5,1],[0,7,6,2],[0,7,3],[1,5,8,4,6,2],[1,5,8,4,6,7,3],[2,6,7,3]]
def jointRootPathsL : Fin 4 → List (Fin 9) :=
  ![[0,6,4,7],[0,6,2],[1,3],[0,6,4,8]]
def jointRootPathsR : Fin 4 → List (Fin 9) :=
  ![[1,5,7],[0,6,2],[1,3],[1,5,8]]
def jointRootVerticesL : Fin 4 → List Vertex :=
  ![[4,8,5,7,0],[4,8,5,1],[4,6,2],[4,8,5,7,3]]
def jointRootVerticesR : Fin 4 → List Vertex :=
  ![[4,6,7,0],[4,8,5,1],[4,6,2],[4,6,7,3]]

def pathLength (l : Parameters) (p : List (Fin 9)) := (p.map l).sum

def descendants (p : Fin 4 → List (Fin 9)) (e : Fin 9) : Finset (Fin 4) :=
  Finset.univ.filter fun a => e ∈ p a

/-- Total length weighted by an arbitrary test on the descendant set.
An omitted arc has no weight. -/
def profile (l : Parameters) (p : Fin 4 → List (Fin 9)) (drop : Fin 9)
    (f : Finset (Fin 4) → ℝ) :=
  ∑ e : Fin 9, if e = drop then 0 else l e * f (descendants p e)

def linked (t j : Parameters) :=
  t 0 = j 0 + j 6 ∧ t 1 = j 1 ∧ t 2 = j 2 ∧ t 3 = j 3 ∧
  j 4 = t 4 + t 6 ∧ j 5 = t 5 + t 6 ∧ t 7 = j 7 ∧ t 8 = j 8

def positive (l : Parameters) := ∀ i, 0 < l i


def directed (E : Fin 9 → Edge) : List (Fin 9) → List Vertex → Bool
  | [], [_] => true
  | e :: es, u :: v :: vs => E e == (u,v) && directed E es (v :: vs)
  | _, _ => false

end PairwiseBlob
