module
public import Mathlib
public section

namespace SPRScoring
open scoped BigOperators

abbrev Vertex (P B : Type) := Sum P (Option B)

def leftV {P B : Type} (x : P) : Vertex P B := .inl x
def rightV {P B : Type} (x : B) : Vertex P B := .inr (some x)

/-- Glue a fixed rooted component at a new vertex subdividing the edge uv. -/
def graft {P B : Type} (H : SimpleGraph P) (G : SimpleGraph B) (s : P) (u v : B) :
    SimpleGraph (Vertex P B) := SimpleGraph.fromRel fun a b =>
  match a, b with
  | .inl x, .inl y => H.Adj x y
  | .inr (some x), .inr (some y) =>
      G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  | .inr none, .inr (some y) => y = u ∨ y = v
  | .inr none, .inl x => x = s
  | _, _ => False

noncomputable def crosses {B : Type} (G : SimpleGraph B) (u v j k : B) : Bool :=
  (G.dist j u + 1 + G.dist v k == G.dist j k) ||
  (G.dist j v + 1 + G.dist u k == G.dist j k)

noncomputable def hdist {B : Type} (G : SimpleGraph B) (u v j : B) : ℕ := 1 + min (G.dist u j) (G.dist v j)

abbrev Cherries := Finset (Finset (Fin 5))

def valid5 (T : Cherries) : Prop :=
  T.card = 2 ∧ (∀ c ∈ T, c.card = 2) ∧ (T : Set (Finset (Fin 5))).Pairwise Disjoint

def path5 (T : Cherries) (i j : Fin 5) : ℤ :=
  if i = j then 0 else if ∃ c ∈ T, i ∈ c ∧ j ∈ c then 2
  else if (∀ c ∈ T, i ∉ c) ∨ (∀ c ∈ T, j ∉ c) then 3 else 4

def start5 : Cherries := {{0,4}, {1,2}}
def target5 : Cherries := {{0,2}, {1,4}}
def neighbor5 : Cherries := {{0,2}, {3,4}}

def risk5 (T : Cherries) : ℤ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if i < j then
    (path5 T i j - path5 start5 i j)^2 + 2 * (path5 T i j - path5 target5 i j)^2 else 0

end SPRScoring
