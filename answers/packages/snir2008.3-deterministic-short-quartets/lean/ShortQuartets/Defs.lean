module

public import Mathlib

@[expose] public section

open scoped BigOperators NNReal

namespace ShortQuartets

/-- Metric realization of a positive weighted binary guide tree.
A point's at most three incident components are numbered, with empty slots allowed.
The geometric fields record path additivity for the realization. -/
structure Guide (n : ℕ) where
  Point : Type
  dist : Point → Point → ℝ≥0
  leaf : Fin n → Point
  leaf_injective : Function.Injective leaf
  dist_self : ∀ x, dist x x = 0
  dist_comm : ∀ x y, dist x y = dist y x
  dist_separates : ∀ x y, dist x y = 0 → x = y
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  midpoint : Point → Point → Point
  midpoint_left : ∀ x y, dist x (midpoint x y) = dist x y / 2
  midpoint_right : ∀ x y, dist y (midpoint x y) = dist x y / 2
  midpoint_unique :
    ∀ x y m, dist x m = dist x y / 2 → dist y m = dist x y / 2 → m = midpoint x y
  gate : Point → Point → Point → Point
  gate_equations :
    ∀ x y w,
      let g := gate x y w
      dist x y = dist x g + dist g y ∧
      dist w x = dist w g + dist g x ∧
      dist w y = dist w g + dist g y ∧
      (dist w (midpoint x y) : ℝ) =
        dist w g + |(dist x g : ℝ) - (dist x y : ℝ) / 2|
  branch : Point → Point → Fin 3
  different_branches :
    ∀ m x y, x ≠ m → y ≠ m →
      (dist x y = dist m x + dist m y ↔ branch m x ≠ branch m y)

abbrev LeafPair (n : ℕ) := Fin n × Fin n

def leafDist {n : ℕ} (T : Guide n) (a b : Fin n) : ℝ≥0 :=
  T.dist (T.leaf a) (T.leaf b)

def quartets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard 4

noncomputable def diameter {n : ℕ} (T : Guide n) (Q : Finset (Fin n)) : ℝ≥0 :=
  (Q.product Q).sup (fun p => leafDist T p.1 p.2)

def lexEarlier {n : ℕ} (p q : LeafPair n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

def guideMidpoint {n : ℕ} (T : Guide n) (p : LeafPair n) : T.Point :=
  T.midpoint (T.leaf p.1) (T.leaf p.2)

noncomputable def pairRadius {n : ℕ} (T : Guide n) (p : LeafPair n) : ℝ≥0 :=
  leafDist T p.1 p.2 / 2

def inBall {n : ℕ} (T : Guide n) (m : T.Point) (r : ℝ≥0) (Q : Finset (Fin n)) :
    Prop :=
  ∀ x ∈ Q, T.dist m (T.leaf x) ≤ r

def isDiameterPair {n : ℕ} (T : Guide n) (Q : Finset (Fin n)) (p : LeafPair n) :
    Prop :=
  p.1 < p.2 ∧ p.1 ∈ Q ∧ p.2 ∈ Q ∧ leafDist T p.1 p.2 = diameter T Q

def emits {n : ℕ} (T : Guide n) (p : LeafPair n) (Q : Finset (Fin n)) : Prop :=
  Q ∈ quartets n ∧ p.1 < p.2 ∧ p.1 ∈ Q ∧ p.2 ∈ Q ∧
    inBall T (guideMidpoint T p) (pairRadius T p) Q ∧
    ∀ q, isDiameterPair T Q q → ¬lexEarlier q p

def diameterOrdered {n : ℕ} (T : Guide n) (stream : List (Finset (Fin n))) : Prop :=
  stream.Nodup ∧
  (∀ Q, Q ∈ stream ↔ Q ∈ quartets n) ∧
  stream.Pairwise (fun U V => diameter T U ≤ diameter T V)

def withBudget {n : ℕ} (stream : List (Finset (Fin n)))
    (F : Finset (Finset (Fin n))) (B : ℕ) : Finset (Finset (Fin n)) :=
  F ∪ ((stream.filter (fun Q => decide (Q ∉ F))).take (B - F.card)).toFinset

noncomputable def atMost {n : ℕ} (T : Guide n) (stream : List (Finset (Fin n))) (h : ℝ≥0) :
    List (Finset (Fin n)) := by
  classical
  exact stream.takeWhile (fun Q => decide (diameter T Q ≤ h))

def hasCenter {n : ℕ} (T : Guide n) (Q : Finset (Fin n)) (m : T.Point) (r : ℝ≥0) :
    Prop :=
  ∃ p : LeafPair n, isDiameterPair T Q p ∧ guideMidpoint T p = m ∧ pairRadius T p = r

noncomputable def insideCount {n : ℕ} (T : Guide n) (m : T.Point) (r : ℝ≥0) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Fin n => T.dist m (T.leaf x) < r)).card

noncomputable def boundaryCount {n : ℕ} (T : Guide n) (m : T.Point) (r : ℝ≥0)
    (j : Fin 3) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Fin n =>
    T.dist m (T.leaf x) = r ∧ T.branch m (T.leaf x) = j)).card

def spanningCount (I : ℕ) (J : Fin 3 → ℕ) : ℤ :=
  (Nat.choose (I + ∑ j, J j) 4 : ℤ) -
    (∑ j, (Nat.choose (I + J j) 4 : ℤ)) + 2 * (Nat.choose I 4 : ℤ)

noncomputable def quartetsAtCenter {n : ℕ} (T : Guide n) (m : T.Point) (r : ℝ≥0) :
    Finset (Finset (Fin n)) := by
  classical
  exact (quartets n).filter (fun Q => hasCenter T Q m r)

end ShortQuartets
