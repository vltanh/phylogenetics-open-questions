import Mathlib

open scoped BigOperators

namespace QuadraticTBR

def disjointCost {S : Type*} [DecidableEq S] (w : ℕ) (a b : Finset S) : ℕ :=
  if Disjoint a b then w else 0

def joinCost {I S : Type*} [DecidableEq S] (sites : Finset I) (w : I → ℕ)
    (a b : I → Finset S) : ℕ :=
  ∑ i ∈ sites, disjointCost (w i) (a i) (b i)

/-- Dense table after processing the coordinates in J. Empty Fitch masks may
    be assigned infinity at the input, so the domain also admits unusable masks. -/
noncomputable def partialTransform {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → ℕ)
    (f : (I → Finset S) → WithTop ℕ) (J : Finset I)
    (target : I → Finset S) : WithTop ℕ := by
  classical
  exact Finset.univ.inf (fun origin : I → Finset S =>
    if ∀ i, i ∉ J → origin i = target i then
      f origin + (joinCost J w origin target : WithTop ℕ)
    else ⊤)

noncomputable def coordinateTransform {I S : Type*} [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → ℕ) (j : I)
    (table : (I → Finset S) → WithTop ℕ)
    (target : I → Finset S) : WithTop ℕ := by
  classical
  exact Finset.univ.inf (fun mask : Finset S =>
    table (Function.update target j mask) +
      (disjointCost (w j) mask (target j) : WithTop ℕ))

inductive Shape where
  | leaf : Fin 7 → Shape
  | fork : Shape → Shape → Shape

open Shape

def merge (a b : Finset Bool × ℕ) : Finset Bool × ℕ :=
  if (a.1 ∩ b.1).Nonempty then (a.1 ∩ b.1, a.2 + b.2)
  else (a.1 ∪ b.1, a.2 + b.2 + 1)

def fitch (pattern : ℕ) : Shape → Finset Bool × ℕ
  | leaf i => ({pattern.testBit i.val}, 0)
  | fork l r => merge (fitch pattern l) (fitch pattern r)

def sampleColumns : List (ℕ × ℕ) :=
  [(9, 2), (15, 4), (17, 1), (19, 2), (20, 4), (21, 4), (23, 8),
   (29, 2), (33, 7), (34, 3), (35, 4), (39, 4), (45, 5), (46, 12),
   (53, 7), (60, 11), (61, 4), (62, 4)]

def sampleStart : Shape :=
  fork (fork (fork (fork (leaf 0) (fork (leaf 2) (leaf 4))) (leaf 1))
    (fork (leaf 3) (leaf 5))) (leaf 6)

def sampleBest : Shape :=
  fork (fork (fork (fork (fork (fork (leaf 0) (leaf 4)) (leaf 2)) (leaf 5))
      (leaf 3)) (leaf 1)) (leaf 6)

def sampleScore (t : Shape) : ℕ :=
  (sampleColumns.map (fun c => c.2 * (fitch c.1 t).2)).sum

end QuadraticTBR
