import Mathlib

/-! Definitions are duplicated verbatim in the independent Palomar Challenge.
No graph datatype is used: positive strict ultrametrics are the explicit coordinate
model of fully resolved equidistant trees. -/

namespace TropicalKernels

open scoped BigOperators

noncomputable section

def SpanCertificate {ι : Type*} (u v : ι → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ i j, (u i - v i) - (u j - v j) ≤ r) ∧
    ∃ i j, (u i - v i) - (u j - v j) = r

def tropicalDist {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ := by
  classical
  exact (insert 0 (Finset.univ.image
    (fun p : ι × ι => (u p.1 - v p.1) - (u p.2 - v p.2)))).sup'
      (by simp) id

structure MetricArray {α : Type*} (D : α → α → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ D i j
  diagonal : ∀ i, D i i = 0
  symmetric : ∀ i j, D i j = D j i
  triangle : ∀ i j k, D i k ≤ D i j + D j k

def qform {α : Type*} [Fintype α] (K : α → α → ℝ) (c : α → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * K i j

def PSD {α : Type*} [Fintype α] (K : α → α → ℝ) : Prop :=
  ∀ c, 0 ≤ qform K c

def CND {α : Type*} [Fintype α] (D : α → α → ℝ) : Prop :=
  ∀ c, (∑ i, c i) = 0 → qform D c ≤ 0

def StrictHeights {q : ℕ} (h : Fin q → ℝ) : Prop :=
  (∀ k, 0 < h k) ∧ StrictMono h

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def edgeLevel {q : ℕ} (e : Edge (q + 1)) : Fin q :=
  ⟨e.val.2.val - 1, by have := e.property; have := e.val.2.isLt; omega⟩

def caterpillar {q : ℕ} (h : Fin q → ℝ) (e : Edge (q + 1)) : ℝ :=
  h (edgeLevel e)

def Ultrametric {n : ℕ} (u : Edge n → ℝ) : Prop :=
  ∀ a b c (hab : a < b) (hbc : b < c),
    let x := u ⟨(a, b), hab⟩
    let y := u ⟨(a, c), lt_trans hab hbc⟩
    let z := u ⟨(b, c), hbc⟩
    x ≤ max y z ∧ y ≤ max x z ∧ z ≤ max x y

def StrictUltrametric {n : ℕ} (u : Edge n → ℝ) : Prop :=
  (∀ e, 0 < u e) ∧
  ∀ a b c (hab : a < b) (hbc : b < c),
    let x := u ⟨(a, b), hab⟩
    let y := u ⟨(a, c), lt_trans hab hbc⟩
    let z := u ⟨(b, c), hbc⟩
    (x < y ∧ y = z) ∨ (y < x ∧ x = z) ∨ (z < x ∧ x = y)

def radius {α : Type*} [Fintype α] (D : α → α → ℝ) : ℝ :=
  ∑ i, ∑ j, D i j

def embeddedHeights {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → α → ℝ) (R : ℝ) (i : α) (k : Fin (Fintype.card α)) : ℝ :=
  (R + 1) * ((k.val : ℝ) + 1) + D i ((Fintype.equivFin α).symm k) / 2

def MetricUniversalPSD (ψ : ℝ → ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (D : α → α → ℝ),
    MetricArray D → PSD (fun i j => ψ (D i j))

def CaterpillarUniversalPSD (ψ : ℝ → ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (q : ℕ)
    (h : α → Fin q → ℝ), (∀ i, StrictHeights (h i)) →
    PSD (fun i j => ψ (tropicalDist (caterpillar (h i)) (caterpillar (h j))))

def bipartiteDist (m : ℕ) (r : ℝ) (i j : Fin 2 × Fin m) : ℝ :=
  if i = j then 0 else if i.1 = j.1 then 2 * r else r

def bipartiteWeight (m : ℕ) (i : Fin 2 × Fin m) : ℝ :=
  if i.1 = 0 then 1 else -1

def witness : Fin 8 → Fin 6 → ℝ := ![
  ![0, 0, 0, -2, -1, -1], ![0, 0, 0, -1, -2, -1],
  ![0, 0, 0, -1, -1, -2], ![0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -2]]

def witnessWeight : Fin 8 → ℝ := ![4, 4, 4, -8, -8, -8, 13, -1]

def positiveLaw : Fin 8 → ℝ := fun i => (![4, 4, 4, 0, 0, 0, 13, 0] : Fin 8 → ℝ) i / 25

def negativeLaw : Fin 8 → ℝ := fun i => (![0, 0, 0, 8, 8, 8, 0, 1] : Fin 8 → ℝ) i / 25

def energy {α : Type*} [Fintype α] (D : α → α → ℝ) (p q : α → ℝ) : ℝ :=
  ∑ i, ∑ j, (2 * p i * q j - p i * p j - q i * q j) * D i j

def witnessDistance : Fin 8 → Fin 8 → ℝ := ![
  ![0, 2, 2, 1, 2, 2, 2, 3], ![2, 0, 2, 2, 1, 2, 2, 3],
  ![2, 2, 0, 2, 2, 1, 2, 1], ![1, 2, 2, 0, 2, 2, 1, 3],
  ![2, 1, 2, 2, 0, 2, 1, 3], ![2, 2, 1, 2, 2, 0, 1, 1],
  ![2, 2, 2, 1, 1, 1, 0, 2], ![3, 3, 1, 3, 3, 1, 2, 0]]

def witnessExponent : Fin 8 → Fin 8 → ℕ := ![
  ![0, 2, 2, 1, 2, 2, 2, 3], ![2, 0, 2, 2, 1, 2, 2, 3],
  ![2, 2, 0, 2, 2, 1, 2, 1], ![1, 2, 2, 0, 2, 2, 1, 3],
  ![2, 1, 2, 2, 0, 2, 1, 3], ![2, 2, 1, 2, 2, 0, 1, 1],
  ![2, 2, 2, 1, 1, 1, 0, 2], ![3, 3, 1, 3, 3, 1, 2, 0]]

def binaryWitness : Fin 8 → Fin 6 → ℝ := fun i k =>
  (![ ![600, 600, 600, 200, 400, 400], ![600, 600, 600, 400, 200, 400],
      ![600, 600, 600, 400, 400, 200], ![600, 600, 600, 399, 599, 599],
      ![600, 600, 600, 599, 399, 599], ![600, 600, 600, 599, 599, 399],
      ![600, 600, 600, 598, 599, 599], ![600, 600, 600, 599, 599, 199]]
      : Fin 8 → Fin 6 → ℝ) i k / 200

def binaryDistance : Fin 8 → Fin 8 → ℝ := fun i j =>
  (![ ![0, 400, 400, 199, 400, 400, 398, 600],
      ![400, 0, 400, 400, 199, 400, 399, 600],
      ![400, 400, 0, 400, 400, 199, 399, 200],
      ![199, 400, 400, 0, 400, 400, 199, 600],
      ![400, 199, 400, 400, 0, 400, 201, 600],
      ![400, 400, 199, 400, 400, 0, 201, 200],
      ![398, 399, 399, 199, 201, 201, 0, 401],
      ![600, 600, 200, 600, 600, 200, 401, 0]]
      : Fin 8 → Fin 8 → ℝ) i j / 200

def edge4Index (e : Edge 4) : Fin 6 :=
  if e.val.1 = 0 then ⟨e.val.2.val - 1, by have := e.val.2.isLt; omega⟩
  else if e.val.1 = 1 then ⟨e.val.2.val + 1, by have := e.val.2.isLt; omega⟩
  else 5

def extensionIndex {n : ℕ} (e : Edge n) : Fin 6 :=
  if h : e.val.2.val < 4 then
    edge4Index ⟨(⟨e.val.1.val, by have := e.property; omega⟩,
      ⟨e.val.2.val, h⟩), by have := e.property; exact_mod_cast this⟩
  else 0

def extendedBinary {n : ℕ} (i : Fin 8) (e : Edge n) : ℝ :=
  binaryWitness i (extensionIndex e) +
    if e.val.2.val < 4 then 0 else (e.val.2.val : ℝ) - 3

def tripod : Fin 4 → Fin 3 → ℝ :=
  ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 0]]

def tripodDistance : Fin 4 → Fin 4 → ℝ :=
  ![![0, 2, 2, 1], ![2, 0, 2, 1], ![2, 2, 0, 1], ![1, 1, 1, 0]]

def tripodWeight : Fin 4 → ℝ := ![1, 1, 1, -3]

def centered {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) : ℝ :=
  u i - (∑ j, u j) / (Fintype.card ι : ℝ)

end
end TropicalKernels
