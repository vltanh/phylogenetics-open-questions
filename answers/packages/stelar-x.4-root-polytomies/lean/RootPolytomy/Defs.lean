import Mathlib

namespace RootPolytomy

inductive RootedTree (X : Type) where
  | leaf : X → RootedTree X
  | node : List (RootedTree X) → RootedTree X

open RootedTree

variable {X : Type}

inductive HasPath : RootedTree X → X → List ℕ → Prop where
  | terminal (x : X) : HasPath (.leaf x) x []
  | below {children : List (RootedTree X)} {c : RootedTree X} {i : ℕ}
      {x : X} {p : List ℕ} (hc : children[i]? = some c) (hp : HasPath c x p) :
      HasPath (.node children) x (i :: p)

def UniqueLabels (T : RootedTree X) : Prop :=
  ∀ x p q, HasPath T x p → HasPath T x q → p = q

inductive Contains : RootedTree X → RootedTree X → Prop where
  | self (T : RootedTree X) : Contains T T
  | below {children : List (RootedTree X)} {c t : RootedTree X}
      (hc : c ∈ children) (ht : Contains c t) : Contains (.node children) t

def lcaDepth : List ℕ → List ℕ → ℕ
  | i :: p, j :: q => if i = j then lcaDepth p q + 1 else 0
  | _, _ => 0

noncomputable def leaves [Fintype X] (T : RootedTree X) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => ∃ p, HasPath T x p)

noncomputable def Shows [DecidableEq X] (T : RootedTree X) (pair : Finset X)
    (outlier : X) : Prop :=
  ∃ (a b : X) (p q r : List ℕ),
    a ≠ b ∧ a ≠ outlier ∧ b ≠ outlier ∧ pair = {a, b} ∧
    HasPath T a p ∧ HasPath T b q ∧ HasPath T outlier r ∧
    lcaDepth p r < lcaDepth p q ∧ lcaDepth q r < lcaDepth p q

noncomputable def pairScore [Fintype X] (T G : RootedTree X) : ℕ := by
  classical
  let choices := (Finset.univ : Finset X).powerset.product (Finset.univ : Finset X)
  exact (choices.filter (fun v => Shows T v.1 v.2 ∧ Shows G v.1 v.2)).card

noncomputable def score [Fintype X] (T : RootedTree X) (G : List (RootedTree X)) : ℕ :=
  (G.map (pairScore T)).sum

def graft (T : RootedTree (Option X)) : RootedTree (Option X) :=
  .node [T, .leaf none]

noncomputable def fullStar [Fintype X] : RootedTree (Option X) :=
  .node ((Finset.univ : Finset X).toList.map (fun x => .leaf (some x)))

noncomputable def paddedGenes [Fintype X] (G : List (RootedTree (Option X))) :
    List (RootedTree (Option X)) :=
  G.map graft ++ [graft fullStar]

noncomputable def offset [Fintype X] (G : List (RootedTree X)) : ℕ :=
  (G.map (fun T => (leaves T).card.choose 2)).sum

structure Split (X : Type) where
  parent : Finset X
  left : Finset X
  right : Finset X

noncomputable def Emits [Fintype X] (T : RootedTree X) (q : Split X) : Prop :=
  ∃ a b : RootedTree X, Contains T (.node [a, b]) ∧
    q.parent = leaves (.node [a, b]) ∧
    ((q.left = leaves a ∧ q.right = leaves b) ∨
      (q.left = leaves b ∧ q.right = leaves a))

noncomputable def Emitted [Fintype X] (G : List (RootedTree X)) (q : Split X) : Prop :=
  ∃ t ∈ G, Emits t q

noncomputable def oldTaxa [Fintype X] : Finset (Option X) :=
  (Finset.univ : Finset X).map ⟨some, Option.some.inj⟩

end RootPolytomy
