module

public import Mathlib

public section

namespace PathRealization

/-- Complete, symmetric, unit-edge demands. Restrict to positive off-diagonal entries. -/
structure Demand (n : ℕ) where
  dist : Fin n → Fin n → ℕ
  symm : ∀ i j, dist i j = dist j i
  diag : ∀ i, dist i i = 0
  pos : ∀ i j, i ≠ j → 0 < dist i j

structure LabeledGraph (n m : ℕ) where
  graph : SimpleGraph (Fin m)
  leaf : Fin n ↪ Fin m

noncomputable def degree {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : ℕ :=
  (G.neighborSet v).ncard

/-- The embedding is injective on path positions, including both endpoints. -/
def IsPath {m : ℕ} (G : SimpleGraph (Fin m)) (s t : Fin m) (d : ℕ)
    (p : Fin (d + 1) ↪ Fin m) : Prop :=
  p 0 = s ∧ p (Fin.last d) = t ∧ ∀ i : Fin d, G.Adj (p i.castSucc) (p i.succ)

def Joins {m : ℕ} (G : SimpleGraph (Fin m)) (s t : Fin m) (d : ℕ) : Prop :=
  ∃ p : Fin (d + 1) ↪ Fin m, IsPath G s t d p

def Network {n m : ℕ} (H : LabeledGraph n m) : Prop :=
  (∀ u v, ∃ d, Joins H.graph u v d) ∧
    (if n = 1 then m = 1 else
      (∀ x, degree H.graph (H.leaf x) = 1) ∧
      ∀ v, (∀ x, H.leaf x ≠ v) → degree H.graph v = 3)

def Fits {n m : ℕ} (D : Demand n) (H : LabeledGraph n m) : Prop :=
  ∀ x y, x < y → Joins H.graph (H.leaf x) (H.leaf y) (D.dist x y)

def Realizable {n : ℕ} (D : Demand n) : Prop :=
  ∃ m, ∃ H : LabeledGraph n m, Network H ∧ Fits D H

def positions {n : ℕ} (D : Demand n) : ℕ :=
  ∑ x : Fin n, ∑ y : Fin n, if x < y then D.dist x y - 1 else 0

/-- Finite classes are named by vertices. Equal position images encode the partition. -/
def Admissible {n : ℕ} (D : Demand n) : Prop :=
  ∃ m, m ≤ n + positions D ∧ ∃ H : LabeledGraph n m,
    ∃ paths : (x y : Fin n) → x < y → (Fin (D.dist x y + 1) ↪ Fin m),
      (∀ x y h, IsPath H.graph (H.leaf x) (H.leaf y) (D.dist x y) (paths x y h)) ∧
      (∀ v, (∃ x, H.leaf x = v) ∨ ∃ x y h i, paths x y h i = v) ∧
      (∀ u v, H.graph.Adj u v ↔ ∃ x y h (i : Fin (D.dist x y)),
        let p := paths x y h
        (p i.castSucc = u ∧ p i.succ = v) ∨ (p i.castSucc = v ∧ p i.succ = u)) ∧
      (∀ x, degree H.graph (H.leaf x) = 1) ∧
      (∀ v, (∀ x, H.leaf x ≠ v) → degree H.graph v ≤ 3)

noncomputable def rowMass {n : ℕ} (length : Fin n → Fin n → ℕ) (x : Fin n) : ℝ :=
  ∑ y : Fin n, if y = x then 0 else 1 / (2 : ℝ) ^ length x y

end PathRealization
