module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace Alloc
open Finset

abbrev Strand := ℕ → ℕ
abbrev Routes (K : Type) := K → Strand
abbrev Price := ℕ → ℕ → ℕ → ℝ → ℝ

def sites {K : Type} [Fintype K] (x : Routes K) (s : ℕ) :=
  univ.image (fun i => x i s)

def arcs {K : Type} [Fintype K] (x : Routes K) (s : ℕ) :=
  univ.image (fun i => (x i s, x i (s+1)))

def Separate {K : Type} (x : Routes K) (a b : ℕ) : Prop :=
  ∀ s, a ≤ s → s ≤ b → Function.Injective (fun i => x i s)

def Diff (x y : Strand) (a b : ℕ) : Prop :=
  ∃ s, a ≤ s ∧ s ≤ b ∧ x s ≠ y s

def Changes {K : Type} [Fintype K] (x y : Routes K) (a b : ℕ) : Prop :=
  ∃ s, a ≤ s ∧ s < b ∧ arcs x s ≠ arcs y s

def cost (w : Price) (x : Strand) (a b : ℕ) (t : ℝ) :=
  ∑ s ∈ Ico a b, w s (x s) (x (s+1)) t

def total {K : Type} [Fintype K] (w : Price) (x : Routes K) (a b : ℕ) (t : ℝ) :=
  ∑ i, cost w (x i) a b t

def Short (w : Price) (t : ℝ) (n : ℕ) (x : Strand) : Prop :=
  ∀ (a b : ℕ) (y : Strand), a ≤ b → b ≤ n → x a = y a → x b = y b →
    Diff x y a b → cost w x a b t < cost w y a b t

def Strong {K : Type} [Fintype K] (w : Price) (t : ℝ) (n : ℕ) (x : Routes K) : Prop :=
  Separate x 0 n ∧ (∀ i, Short w t n (x i)) ∧
    ∀ (a b : ℕ) (y : Routes K), a ≤ b → b ≤ n →
    sites x a = sites y a → sites x b = sites y b →
    Changes x y a b → total w x a b t < total w y a b t

def Test (u v : ℝ) (f g : ℝ → ℝ) : Prop :=
  f u < g u → f v ≤ g v

structure Cuts (n r : ℕ) where
  d : ℕ → ℕ
  e : ℕ → ℕ
  start : d 0 = 0
  finish : d (r+1) = n
  sorted : ∀ a b, a ≤ b → b ≤ r+1 → d a ≤ d b
  inside : ∀ j, 0 < j → j ≤ r → d j ≤ e j ∧ e j ≤ d (j+1)

def Meets {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K)
    (a : ℕ) (i j : K) (s : ℕ) : Prop :=
  c.d a ≤ s ∧ s ≤ c.e a ∧ x i s = y j s

def Full {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K) : Prop :=
  ∀ a, 0 < a → a ≤ r → ∀ j, ∃ i s, Meets c x y a i j s

def Contacts {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K)
    (pt : ℕ → K → K → ℕ) : Prop :=
  ∀ a i j, (∃ s, Meets c x y a i j s) → Meets c x y a i j (pt a i j)

def Checks {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ) : Prop :=
  (∀ a b, 0 < a → a < b → b ≤ r → b ≤ a+h → ∀ i j,
    Meets c x y a i j (pt a i j) → Meets c x y b i j (pt b i j) →
    Test u v (cost w (x i) (pt a i j) (pt b i j))
      (cost w (y j) (pt a i j) (pt b i j))) ∧
  (∀ a b, a < b → b ≤ r+1 → b ≤ a+h →
    Test u v (total w x (c.d a) (c.d b)) (total w y (c.d a) (c.d b)))

def ConvexOnSteps (p : ℕ → Prop) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → p a → p c → p b

def flips (p : ℕ → Prop) (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (fun i => ¬(p i ↔ p (i+1)))

def hits {K L : Type} (x : Routes K) (y : Routes L) (ij : K × L) (s : ℕ) :=
  x ij.1 s = y ij.2 s

def events {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L) (n : ℕ) :=
  univ.biUnion (fun ij => flips (hits x y ij) n)

end Alloc
