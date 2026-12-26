module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
@[expose] public section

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

noncomputable section
open Finset

def dist5 (T U : Cherries) : ℤ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if i < j then (path5 T i j - path5 U i j)^2 else 0

def loss5 (weight : ℝ) (T : Cherries) :=
  (dist5 T start5 : ℝ) + weight*(dist5 T target5 : ℝ)

inductive Branch where
  | leaf (x : ℕ)
  | fork (l r : Branch)
  deriving DecidableEq

open Branch

abbrev BTree := Branch × Branch

def home8 : BTree :=
  (fork (fork (leaf 0) (leaf 1)) (fork (leaf 2) (leaf 3)),
   fork (leaf 4) (fork (leaf 5) (fork (leaf 6) (leaf 7))))

def aim8 : BTree :=
  (fork (leaf 0) (fork (leaf 1) (fork (leaf 2) (leaf 3))),
   fork (fork (leaf 6) (leaf 7)) (fork (leaf 5) (leaf 4)))

def data8 : List (ℕ × BTree) :=
  [(2,home8),
   (1,fork (leaf 0) (fork (leaf 3) (fork (leaf 1) (leaf 2))),aim8.2),
   (1,fork (leaf 0) (fork (leaf 2) (fork (leaf 1) (leaf 3))),aim8.2),
   (1,fork (leaf 1) (fork (leaf 2) (leaf 3)),
     fork (fork (leaf 0) (leaf 5)) (fork (leaf 4) (fork (leaf 6) (leaf 7))))]

def descendInto : Branch → Branch → List Branch
  | leaf _, _ => []
  | fork l r, p =>
    let a := fork r p
    let b := fork l p
    fork l a :: fork r b :: (descendInto l a ++ descendInto r b)

def alternatives (b : Branch) : List Branch :=
  match b with
  | leaf _ => []
  | fork l r => descendInto l r ++ descendInto r l

def cutsAt : Branch → Branch → List BTree
  | leaf _, _ => []
  | fork l r, p =>
    (p, fork l r) :: (l, fork r p) :: (r, fork l p) ::
      (cutsAt l (fork r p) ++ cutsAt r (fork l p))

def regrafts (t : BTree) : List BTree :=
  (cutsAt t.1 t.2 ++ cutsAt t.2 t.1).flatMap
    (fun e => (alternatives e.2).map (Prod.mk e.1))

def depths : Branch → ℕ → List (ℕ × ℕ)
  | leaf i, h => [(i,h)]
  | fork u v, h => depths u (h+1) ++ depths v (h+1)

def crossPaths (a b : Branch) (h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (depths a h).flatMap (fun x => (depths b 0).map fun y => (x.1,y.1,x.2+y.2))

def insidePaths : Branch → List (ℕ × ℕ × ℕ)
  | leaf _ => []
  | fork l r => insidePaths l ++ insidePaths r ++ crossPaths l r 2

def paths (t : BTree) := insidePaths t.1 ++ insidePaths t.2 ++ crossPaths t.1 t.2 1

def lengthAt (t : BTree) (i j : ℕ) : ℕ :=
  (paths t).foldl (fun s e => if (e.1 == i && e.2.1 == j) || (e.1 == j && e.2.1 == i)
    then e.2.2 else s) 0

def cost8 (i j d : ℕ) : ℕ :=
  (data8.map fun r =>
    let v := lengthAt r.2 i j
    r.1 * ((v-d)+(d-v))^2).sum

def loss8 (t : BTree) : ℕ :=
  ((paths t).map fun e => cost8 e.1 e.2.1 e.2.2).sum

def leaves : Branch → ℕ
  | leaf _ => 1
  | fork a b => leaves a + leaves b

def heightSum : Branch → ℕ
  | leaf _ => 0
  | fork a b => heightSum a + heightSum b + leaves a + leaves b

def shift (a b : Branch) : ℝ := (heightSum b : ℝ) - (heightSum a : ℝ)

def charge (W A d : ℝ) := W*d^2 - 2*A*d

def movesInto (k d u v : ℝ) :=
  (u = 0 ∧ v = 0) ∨ (u = 1 ∧ (v = 0 ∨ v = 1) ∧ d = 1-k)

abbrev Line := ℝ × ℝ

def atPoint (l : Line) (x : ℝ) := l.2 + l.1*x

def turn (a b c : Line) :=
  (b.2-a.2)*(b.1-c.1) < (c.2-b.2)*(a.1-b.1)

def envelope : List Line → Prop
  | [] | [_] => True
  | [a,b] => b.1 < a.1
  | a :: b :: c :: tail => b.1 < a.1 ∧ turn a b c ∧ envelope (b :: c :: tail)

def adjacent5 (s t : Cherries) : Prop :=
  t ≠ s ∧ ∃ c ∈ s, ∃ d ∈ t, c = d ∨ Disjoint c d

end
end SPRScoring
