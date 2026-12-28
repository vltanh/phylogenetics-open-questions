module

public import CoopMinimumFaces.SearchDefs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces.Area
open Finset
noncomputable section
open scoped Classical

variable {I V T : Type} [Fintype I]

/-- The cyclic sum of adjacent minors of a boundary table. -/
def area (s : Equiv.Perm I) (D : I → I → ℤ) : ℤ :=
  ∑ i, ∑ j, (D i j * D (s i) (s j) - D i (s j) * D (s i) j)

def mixed (s : Equiv.Perm I) (D : I → I → ℤ) (i j : I) : ℤ :=
  D (s i) (s j) + D (s.symm i) (s.symm j) - D (s i) (s.symm j) - D (s.symm i) (s j)

/-- A Kalmanson minor at each position where the two tables may differ. -/
def regular (s : Equiv.Perm I) (D : I → I → ℤ) : Prop :=
  ∀ i j, i ≠ j → s i ≠ j → s j ≠ i → 0 ≤ mixed s D i j

def bit (P : Prop) : ℤ := if P then 1 else 0

def changes (s : Equiv.Perm I) (p : I → Prop) : ℤ :=
  ∑ i, bit (p i ≠ p (s i))

def variation (s : Equiv.Perm I) (p : I → V → ℤ) (x y : V) : ℤ :=
  changes s fun i => p i x = p i y

def flux (s : Equiv.Perm I) (p : I → V → ℤ) (x y : V) : ℤ :=
  ∑ i, (p i x * p (s i) y - p i y * p (s i) x)

def step (p : I → V → ℤ) (x y : V) : Prop :=
  ∀ i, -1 ≤ p i y - p i x ∧ p i y - p i x ≤ 1

def triangle (w : V → V → ℤ) (a : V × V × V) : ℤ :=
  w a.1 a.2.1 + w a.2.1 a.2.2 + w a.2.2 a.1

/-- Geodesic witnesses from the rim. Cones over alternating pairs intersect. -/
structure Fans (s : Equiv.Perm I) (p : I → V → ℤ) (d : V → V → ℤ)
    (path : I → V → Set V) : Prop where
  tight : ∀ i x z, z ∈ path i x → p i x = p i z + d z x
  via : ∀ i y z, p i y ≤ p i z + d z y
  meet : ∀ x y i j, i ≠ j →
    ∃ k l z, (k = i ∨ k = j) ∧ (l = s i ∨ l = s j) ∧ z ∈ path k x ∧ z ∈ path l y

/-- Oriented triangles with boundary r and integer distance labels p. -/
structure DiskData [Fintype T] (s : Equiv.Perm I) (r : I → V) (f : T → V × V × V)
    (p : I → V → ℤ) : Prop where
  boundary : ∀ w : V → V → ℤ, (∀ x y, w x y = -w y x) →
    ∑ t, triangle w (f t) = ∑ i, w (r i) (r (s i))
  edges : ∀ t, step p (f t).1 (f t).2.1 ∧ step p (f t).2.1 (f t).2.2 ∧
    step p (f t).2.2 (f t).1
  geodesics : ∃ d path, Fans s p d path

/-- Distance from zero along the shorter arc. -/
def arc {n : ℕ} (j : Fin n) : ℤ := ↑(min j.val (n - j.val))

/-- Each row is the cycle distance in coordinates starting at its base vertex. -/
structure IsCycle (s : Equiv.Perm I) (D : I → I → ℤ) (n : ℕ) : Prop where
  size : 3 ≤ n
  card : Fintype.card I = n
  symm : ∀ i j, D i j = D j i
  rotate : ∀ i j, D (s i) (s j) = D i j
  row : ∀ i, ∃ c : I ≃ Fin n, ∀ j, c (s j) = finRotate n (c j) ∧ D i j = arc (c j)

def parity (n : ℕ) : ℤ := ↑(n % 2)

/-- The local comparisons used to allow a change in the boundary edge length. -/
structure UnitTable (s : Equiv.Perm I) (D : I → I → ℤ) : Prop where
  regularity : regular s D
  diagonal : ∀ i, D i i = 0
  symmetric : ∀ i j, D i j = D j i
  rim : ∀ i, D i (s i) = 1
  three : ∀ i, D i (s (s (s i))) ≤ 3

/-- Cyclic distances to a pair of positions at circumference m. -/
def circ (m x y : ℤ) : ℤ := min |x-y| (m - |x-y|)

end
end CoopMinimumFaces.Area
