module

public import Mathlib

@[expose] public section

namespace QuasiOctree

noncomputable section

open scoped BigOperators

abbrev Coordinate (k : ℕ) := Fin k → ℕ
abbrev Mask (k : ℕ) := Finset (Fin k)

structure Problem (k : ℕ) where
  lengths : Coordinate k
  symbol : Fin k → ℕ → ℕ
  weight : Fin k → Fin k → ℝ
  substitution : ℕ → ℕ → ℝ
  extension : ℝ
  opening : ℝ

def advance {k : ℕ} (x : Coordinate k) (a : Mask k) : Coordinate k :=
  fun i => x i + if i ∈ a then 1 else 0

def boundedOn {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k) : Prop :=
  ∀ i ∈ T, x i ≤ P.lengths i

def finishedOn {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k) : Prop :=
  ∀ i ∈ T, x i = P.lengths i

def legal {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k) (a : Mask k) : Prop :=
  a.Nonempty ∧ a ⊆ T ∧ boundedOn P T (advance x a)

def pairs {k : ℕ} (T : Mask k) : Finset (Fin k × Fin k) :=
  (T.product T).filter fun ij => ij.1 < ij.2

def pairColumn {k : ℕ} (P : Problem k) (x : Coordinate k)
    (p a : Mask k) (i j : Fin k) : ℝ :=
  if i ∈ a ∧ j ∈ a then
    P.substitution (P.symbol i (x i)) (P.symbol j (x j))
  else if i ∈ a ∨ j ∈ a then
    P.extension + if (i ∈ p ↔ i ∈ a) ∧ (j ∈ p ↔ j ∈ a) then 0 else P.opening
  else 0

def column {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p a : Mask k) : ℝ :=
  ∑ ij ∈ pairs T, P.weight ij.1 ij.2 * pairColumn P x p a ij.1 ij.2

def completion {k : ℕ} (P : Problem k) (T : Mask k) :
    Coordinate k → List (Mask k) → Prop
  | x, [] => finishedOn P T x
  | x, a :: rest => legal P T x a ∧ completion P T (advance x a) rest

def cost {k : ℕ} (P : Problem k) (T : Mask k) :
    Coordinate k → Mask k → List (Mask k) → ℝ
  | _, _, [] => 0
  | x, p, a :: rest => column P T x p a + cost P T (advance x a) a rest

def suffix {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k) (p : Mask k) : ℝ :=
  sInf {u : ℝ | ∃ path, completion P T x path ∧ cost P T x p path = u}

def pairPartition {k : ℕ} (groups : Finset (Mask k)) : Prop :=
  (∀ T ∈ groups, T.card = 2 ∨ T.card = 3) ∧
    ∀ i j : Fin k, i < j → (groups.filter (fun T => i ∈ T ∧ j ∈ T)).card = 1

def bound {k : ℕ} (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) : ℝ :=
  ∑ T ∈ groups, suffix P T x (p ∩ T)

def reducedCost {k : ℕ} (P : Problem k) (groups : Finset (Mask k)) :
    Coordinate k → Mask k → List (Mask k) → ℝ
  | _, _, [] => 0
  | x, p, a :: rest =>
      column P Finset.univ x p a + bound P groups (advance x a) a -
        bound P groups x p + reducedCost P groups (advance x a) a rest

structure Box where
  low : Coordinate 3
  high : Coordinate 3

def Box.contains (B : Box) (x : Coordinate 3) : Prop :=
  ∀ i, B.low i ≤ x i ∧ x i ≤ B.high i

def Box.halo (B : Box) (P : Problem 3) (x : Coordinate 3) : Prop :=
  ¬ B.contains x ∧ boundedOn P Finset.univ x ∧
    ∀ i, B.low i ≤ x i ∧ x i ≤ B.high i + 1

def BellmanOn (P : Problem 3) (B : Box) (table : Coordinate 3 → Mask 3 → ℝ) : Prop := by
  classical
  exact
  ∀ x p, B.contains x → boundedOn P Finset.univ x →
    if finishedOn P Finset.univ x then table x p = 0 else
      table x p = sInf {v : ℝ | ∃ a, legal P Finset.univ x a ∧
        v = column P Finset.univ x p a + table (advance x a) a}

def extentAt (L level : ℕ) : ℕ := (L + 2 ^ level - 1) / 2 ^ level

def boundaryInstance : Problem 2 where
  lengths := ![2, 1]
  symbol := fun row _ => row.val
  weight := fun _ _ => 1
  substitution := fun a b => if a = b then 0 else 20
  extension := 1
  opening := 5

def freeFirst {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k) : ℝ :=
  sInf {v : ℝ | ∃ p : Mask k, p ⊆ T ∧ suffix P T x p = v}

end

end QuasiOctree
