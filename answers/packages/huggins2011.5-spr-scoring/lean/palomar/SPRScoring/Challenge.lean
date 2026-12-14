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

namespace SPRScoringChallenge
open SPRScoring Finset
open scoped Classical

theorem graftGeometry {P B : Type} [Fintype P] [Fintype B]
    (H : SimpleGraph P) (G : SimpleGraph B) (hH : H.IsTree) (hG : G.IsTree)
    (s : P) (u v : B) (he : G.Adj u v) (x y : P) (j k : B) :
    (graft H G s u v).dist (leftV x) (leftV y) = H.dist x y ∧
    (graft H G s u v).dist (rightV j) (rightV k) =
      G.dist j k + (if crosses G u v j k then 1 else 0) ∧
    (graft H G s u v).dist (leftV x) (rightV j) = H.dist x s + 1 + hdist G u v j := by
  sorry

theorem subdivisionCharge (W A d : ℝ) :
    W*(d+1)^2 - 2*A*(d+1) - (W*d^2 - 2*A*d) = W*(2*d+1)-2*A := by
  sorry

theorem crossMoment {p : ℕ} (W h : ℝ) (a A : Fin p → ℝ) :
    (∑ x, (W*(a x+h)^2-2*A x*(a x+h))) =
    (∑ x, (W*(a x)^2-2*A x*a x)) + (p : ℝ)*W*h^2 +
    2*h*(∑ x, (W*a x-A x)) := by
  sorry

theorem increment (W A d x : ℝ) :
    charge W A (d+x) - charge W A d = 2*(W*d-A)*x + W*x^2 := by
  sorry

theorem singleCross {p b : ℕ} (W : ℝ) (A d : Fin p → Fin b → ℝ) (x : Fin b → ℝ) :
    (∑ j, ∑ i, (charge W (A i j) (d i j+x j) - charge W (A i j) (d i j))) =
      (∑ j, (∑ i, 2*(W*d i j - A i j))*x j) + W*p*(∑ j, (x j)^2) := by
  sorry

theorem residualCharge (W l z r lr zp zc zr : ℝ) :
    (zc-zp-zr + W*(l-z)*z) + (-(lr-zr) + W*(l-z)*r) =
    zc - zp - lr + W*(l-z)*(z+r) := by
  sorry

theorem heightStep {b : ℕ} (k : ℝ) (d g u v : Fin b → ℝ)
    (h : ∀ j, movesInto k (d j) (u j) (v j)) :
    let y := fun j => d j + 1 - u j - v j
    (∑ j, y j) = (∑ j, d j) + b - ((∑ j, u j) + ∑ j, v j) ∧
    (∑ j, g j*y j) = (∑ j, g j*d j) + (∑ j, g j) -
      (∑ j, g j*u j) - (∑ j, g j*v j) ∧
    (∑ j, (y j)^2) = (∑ j, (d j)^2) + 2*(∑ j, d j) +
      2*(k-1)*((∑ j, u j) + ∑ j, v j) + b - (∑ j, u j) + (∑ j, v j) := by
  sorry

theorem coupleCross {p b : ℕ} (W : ℝ) (A d : Fin p → Fin b → ℝ)
    (x : Fin p → ℝ) (y : Fin b → ℝ) :
    (∑ i, ∑ j, charge W (A i j) (d i j+x i+y j)) =
    (∑ i, ∑ j, charge W (A i j) (d i j+x i)) +
    (∑ i, ∑ j, charge W (A i j) (d i j+y j)) -
    (∑ i, ∑ j, charge W (A i j) (d i j)) + 2*W*(∑ i, x i)*(∑ j, y j) := by
  sorry

theorem combine (W x u base p q : ℝ) :
    atPoint (2*W*u,p) x + q - base = p+q-base+2*W*x*u := by
  sorry

theorem discard (a b c : Line) (x : ℝ) (h : b.1 < a.1) (k : c.1 < b.1)
    (bad : ¬ turn a b c) : atPoint a x < atPoint b x ∨ atPoint c x ≤ atPoint b x := by
  sorry

theorem advance (a b : Line) (x y : ℝ) (h : b.1 < a.1) (xy : x ≤ y)
    (p : atPoint b x ≤ atPoint a x) : atPoint b y ≤ atPoint a y := by
  sorry

theorem front (a b : Line) (l : List Line) (x : ℝ) (e : envelope (a :: b :: l))
    (p : atPoint a x < atPoint b x) : ∀ c ∈ b :: l, atPoint a x < atPoint c x := by
  sorry

theorem strictTrap :
    risk5 start5 = 32 ∧
    (∀ T : Cherries, valid5 T → (start5 ∩ T).card = 1 → risk5 T = 34) ∧
    risk5 neighbor5 = 26 := by
  sorry

theorem values5 (w : ℝ) :
    loss5 w start5 = 16*w ∧ loss5 w neighbor5 = 14+6*w ∧ loss5 w target5 = 16 := by
  sorry

theorem weightedTrap (w : ℝ) (hw : 1 < w) (T : Cherries) (v : valid5 T) :
    (T ≠ target5 → loss5 w target5 < loss5 w T) ∧
    ((start5 ∩ T).card = 1 → (loss5 w start5 < loss5 w T ↔ w < 3)) ∧
    (T ≠ target5 → T ≠ start5 → loss5 w neighbor5 ≤ loss5 w T) ∧
    (loss5 w neighbor5 < loss5 w start5 ↔ 7 < 5*w) := by
  sorry

theorem escape (w : ℝ) (h : 1 < w) :
    adjacent5 start5 neighbor5 ∧ (neighbor5 ∩ target5).card = 1 ∧
    ¬adjacent5 start5 target5 ∧
    (∀ t, valid5 t → adjacent5 start5 t → loss5 w neighbor5 ≤ loss5 w t) ∧
    (loss5 w neighbor5 < loss5 w start5 ↔ 7 < 5*w) := by
  sorry

theorem threshold (a b u v : Branch) (n : leaves a + leaves b ≤ 7)
    (e : u ∈ alternatives a) (f : v ∈ alternatives b)
    (W base l r : ℝ) (hl : base ≤ l) (hr : base ≤ r) :
    base ≤ l + r - base + 2*W*shift a u*shift b v := by
  sorry

theorem mapBarrier :
    loss8 home8 = 107 ∧ (∀ t ∈ regrafts home8, 108 ≤ loss8 t) ∧
    aim8.1 ∈ alternatives home8.1 ∧ aim8.2 ∈ alternatives home8.2 ∧
    loss8 (aim8.1,home8.2) = 112 ∧ loss8 (home8.1,aim8.2) = 108 ∧ loss8 aim8 = 103 := by
  sorry

end SPRScoringChallenge
