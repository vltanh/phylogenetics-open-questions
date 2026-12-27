import Mathlib

open scoped BigOperators

noncomputable section

namespace PottsGrid

def channel (q : ℕ) (fidelity : ℝ) (i j : Fin q) : ℝ :=
  (if i = j then fidelity else 0) + (1 - fidelity) / (q : ℝ)

def stochastic {X Y : Type} [Fintype Y] (K : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1

structure IndexedTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  fixesRoot : parent root = root
  earlierParent : ∀ v, v ≠ root → parent v < v
  leaves : Finset (Fin n)
  leafSpec : ∀ v, v ∈ leaves ↔ ∀ u, u ≠ root → parent u ≠ v

def treeLeafLaw {n q : ℕ} (T : IndexedTree n) (fidelity : Fin n → ℝ)
    (rootState : Fin q) (y : (v : T.leaves) → Fin q) : ℝ := by
  classical
  exact ∑ x : Fin n → Fin q,
    if x T.root = rootState ∧ (∀ v : T.leaves, x v.1 = y v) then
      ∏ v ∈ Finset.univ.erase T.root, channel q (fidelity v) (x (T.parent v)) (x v)
    else 0

def maxLikelihood {q : ℕ} {Y : Type} (K : Fin q → Y → ℝ) (y : Y) : ℝ :=
  sSup (Set.range fun i => K i y)

def maxPosterior {q : ℕ} {Y : Type} (K : Fin q → Y → ℝ) (y : Y) : ℝ :=
  maxLikelihood K y / ∑ i, K i y

def tieVector {q : ℕ} {Y : Type} (K : Fin q → Y → ℝ) (y : Y) (i : Fin q) : ℝ := by
  classical
  exact if K i y = maxLikelihood K y then
    1 / ((Finset.univ.filter fun j => K j y = maxLikelihood K y).card : ℝ) else 0

def calibratedFidelity {q : ℕ} {Y : Type} [Fintype Y] (K : Fin q → Y → ℝ) : ℝ :=
  ((∑ y, maxLikelihood K y) - 1) / ((q : ℝ) - 1)

def matchMean (q : ℕ) (d a c : ℝ) : ℝ :=
  (1 + ((q : ℝ) - 1) * (a * c * d)) / (q : ℝ)

def roundThreshold (r : ℝ) (L : ℕ) : ℝ := (r^(6*L) + r^(6*L+1)) / 2

def separatedQuartet {V : Type} (d : V → V → ℕ) (u v w z : V) : Prop :=
  d u w + d v z < d u v + d w z ∨ d u z + d v w < d u v + d w z

def shortQuartet {V : Type} (d : V → V → ℕ) (L : ℕ) (u v w z : V) : Prop :=
  d u v ≤ 6*L ∧ d u w ≤ 6*L ∧ d u z ≤ 6*L ∧
  d v w ≤ 6*L ∧ d v z ≤ 6*L ∧ d w z ≤ 6*L

def distinctQuartet {V : Type} (u v w z : V) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

abbrev Address (b h : ℕ) := (ℓ : Fin (h+1)) × (Fin ℓ → Fin b)
abbrev Leaf (b h : ℕ) := Fin h → Fin b
abbrev Pattern (b h q : ℕ) := Leaf b h → Fin q

def root (b h : ℕ) : Address b h :=
  ⟨⟨0, Nat.zero_lt_succ h⟩, fun a => Fin.elim0 a⟩

def downPrefix {b h : ℕ} (v : Address b h) : Address b h :=
  ⟨⟨v.1.val - 1, by omega⟩, fun a => v.2 ⟨a.val, lt_of_lt_of_le a.isLt (Nat.sub_le _ _)⟩⟩

def leafAddress {b h : ℕ} (a : Leaf b h) : Address b h :=
  ⟨⟨h, Nat.lt_succ_self h⟩, a⟩

def «prefix» {b h : ℕ} (j : Fin h) (a : Leaf b h) : Address b h :=
  ⟨⟨j.val + 1, by omega⟩, fun i => a ⟨i.val, by omega⟩⟩

def completeLeafLaw {b h q : ℕ} (fidelity : Address b h → ℝ)
    (labels : Equiv.Perm (Leaf b h)) (i : Fin q) (y : Pattern b h q) : ℝ := by
  classical
  exact ∑ x : Address b h → Fin q,
    if x (root b h) = i ∧ (∀ a, x (leafAddress (labels a)) = y a) then
      ∏ v ∈ Finset.univ.erase (root b h),
        channel q (fidelity v) (x (downPrefix v)) (x v)
    else 0

def homogeneousSuccess (b h q : ℕ) (theta : ℝ) : ℝ :=
  (∑ y : Pattern b h q, maxLikelihood (completeLeafLaw (fun _ => theta) (Equiv.refl _)) y) /
    (q : ℝ)

def leafGridDistance {b h L : ℕ} (units : Address b h → Fin L)
    (labels : Equiv.Perm (Leaf b h)) (a c : Leaf b h) : ℕ := by
  classical
  exact ∑ j : Fin h, if «prefix» j (labels a) = «prefix» j (labels c) then 0 else
    (units («prefix» j (labels a))).val + (units («prefix» j (labels c))).val + 2

def gridPatternLaw {b h q L : ℕ} (r : ℝ) (units : Address b h → Fin L)
    (labels : Equiv.Perm (Leaf b h)) (y : Pattern b h q) : ℝ :=
  (∑ i : Fin q, completeLeafLaw (fun v => r^((units v).val+1)) labels i y) / (q : ℝ)

end PottsGrid
