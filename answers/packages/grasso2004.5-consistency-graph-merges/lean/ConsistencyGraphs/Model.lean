module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace ConsistencyGraphs

variable {A B R : Type*}

def guidePrefix : List Bool → List Bool → List Bool
  | a :: x, b :: y => if a = b then a :: guidePrefix x y else []
  | _, _ => []

def oppositeChildren (node x y : List Bool) : Prop :=
  (List.IsPrefix (node ++ [false]) x ∧ List.IsPrefix (node ++ [true]) y) ∨
    (List.IsPrefix (node ++ [true]) x ∧ List.IsPrefix (node ++ [false]) y)

noncomputable def library [Fintype R] (w : R → R → ℝ) (a b : R) : ℝ :=
  w a b + ∑ z, min (w a z) (w z b)

noncomputable def pool (c : R → R → ℝ) (α : R → ℝ)
    (U V : Finset R) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ V, α a * α b * c a b

abbrev Score := WithBot ℤ

def predecessorProduct (P : Finset A) (Q : Finset B)
    (s : A → B → Score) (g : A → Score) (h : B → Score) : Score :=
  (P.product Q).sup fun (a, b) => s a b + g a + h b

def predecessorStaged (P : Finset A) (Q : Finset B)
    (s : A → B → Score) (g : A → Score) (h : B → Score) : Score :=
  Q.sup fun b => (P.sup fun a => s a b + g a) + h b

inductive Merged (A B : Type*) (k : ℕ)
  | left (a : A)
  | right (b : B)
  | shared (i : Fin k)

def labelLeft {k : ℕ} (tag : A → Option (Fin k)) (a : A) : Merged A B k :=
  match tag a with
  | none => .left a
  | some i => .shared i

def labelRight {k : ℕ} (tag : B → Option (Fin k)) (b : B) : Merged A B k :=
  match tag b with
  | none => .right b
  | some i => .shared i

def mergedEdges {k : ℕ} (E : A → A → Prop) (F : B → B → Prop)
    (l : A → Option (Fin k)) (r : B → Option (Fin k)) (x y : Merged A B k) : Prop :=
  (∃ a a', E a a' ∧ labelLeft l a = x ∧ labelLeft l a' = y) ∨
    (∃ b b', F b b' ∧ labelRight r b = x ∧ labelRight r b' = y)

def IsAcyclic {X : Type*} (E : X → X → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen E x x

def UniqueTag {X : Type*} {k : ℕ} (tag : X → Option (Fin k)) : Prop :=
  ∀ x y i, tag x = some i → tag y = some i → x = y

def ForwardTags {X : Type*} {k : ℕ}
    (E : X → X → Prop) (tag : X → Option (Fin k)) : Prop :=
  ∀ x y i j, tag x = some i → tag y = some j → Relation.TransGen E x y → i < j

end ConsistencyGraphs
-- END SHARED DEFINITIONS
