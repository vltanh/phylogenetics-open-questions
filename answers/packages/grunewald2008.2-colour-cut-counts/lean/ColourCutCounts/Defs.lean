module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ColourCutCounts

noncomputable section

structure Quartet (X : Type*) where
  a : X
  b : X
  c : X
  d : X
  distinct : [a, b, c, d].Nodup

variable {X : Type*} [DecidableEq X]

def crosses (S : Finset X) (a b : X) : Prop :=
  (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)

def legal (q : Quartet X) (S : Finset X) : Prop :=
  ¬(crosses S q.a q.b ∧ crosses S q.c q.d)

def separates (q : Quartet X) (S : Finset X) : Prop :=
  (q.a ∈ S ∧ q.b ∈ S ∧ q.c ∉ S ∧ q.d ∉ S) ∨
    (q.c ∈ S ∧ q.d ∈ S ∧ q.a ∉ S ∧ q.b ∉ S)

def splitCompatible (S T : Finset X) : Prop :=
  ¬ ∃ a b c d : X,
    (a ∈ S ∧ a ∈ T) ∧ (b ∈ S ∧ b ∉ T) ∧
    (c ∉ S ∧ c ∈ T) ∧ (d ∉ S ∧ d ∉ T)

def bit (S : Finset X) (v : X) : ℤ := if v ∈ S then 1 else 0

def crossedPolynomial (q : Quartet X) (S : Finset X) : ℤ :=
  (bit S q.a * (1 - bit S q.b) + bit S q.b * (1 - bit S q.a)) *
    (bit S q.c * (1 - bit S q.d) + bit S q.d * (1 - bit S q.c))

def rankedZeta (f : Finset X → ℤ) (k : ℕ) (S : Finset X) : ℤ :=
  ∑ A ∈ S.powerset.filter (fun A => A.card = k), f A

def mobiusAt (f : Finset X → ℤ) (S : Finset X) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ)^(S.card - T.card) * f T

def layerProduct (f : Finset X → ℤ) (k : ℕ) (S : Finset X) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (k - 1), rankedZeta f j S * rankedZeta f (k - j) S

inductive Hierarchy (X : Type*) where
  | leaf (x : X)
  | join (left right : Hierarchy X)

def Hierarchy.labels : Hierarchy X → Finset X
  | .leaf x => {x}
  | .join left right => left.labels ∪ right.labels

def Hierarchy.valid (allow : Finset X → Bool) : Hierarchy X → Prop
  | .leaf _ => True
  | .join left right =>
      Disjoint left.labels right.labels ∧
      allow (left.labels ∪ right.labels) = true ∧
      left.valid allow ∧ right.valid allow

def Hierarchy.occurs (S : Finset X) : Hierarchy X → ℕ
  | .leaf _ => 0
  | .join left right =>
      (if left.labels ∪ right.labels = S then 1 else 0) +
        left.occurs S + right.occurs S

def enumerate (allow : Finset X → Bool) : ℕ → Finset X → List (Hierarchy X)
  | 0, _ => []
  | k + 1, S =>
      if S.card = 1 then S.toList.map Hierarchy.leaf
      else if allow S then
        (S.powerset.filter fun A => A.Nonempty ∧ (S \ A).Nonempty).toList.flatMap
          (fun A => (enumerate allow k A).flatMap
            (fun left => (enumerate allow k (S \ A)).map (Hierarchy.join left)))
      else []

def count (allow : Finset X → Bool) (S : Finset X) : ℕ :=
  (enumerate allow S.card S).length

end

end ColourCutCounts
