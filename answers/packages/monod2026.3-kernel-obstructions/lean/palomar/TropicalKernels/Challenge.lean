import Mathlib

/-! Independent statements; deliberate Challenge placeholders only. -/

-- BEGIN SHARED DEFINITIONS Defs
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
-- END SHARED DEFINITIONS Defs

-- BEGIN SHARED DEFINITIONS Nugget
namespace TropicalKernels
open scoped BigOperators
noncomputable section

/-- A two-block metric with independently chosen within- and between-block scales. -/
def twoScaleDist (m : ℕ) (a b : ℝ) (i j : Fin 2 × Fin m) : ℝ :=
  if i = j then 0 else if i.1 = j.1 then a else b

def equilateralDist (m : ℕ) (r : ℝ) (i j : Fin m) : ℝ :=
  if i = j then 0 else r

/-- A finite zero-distance class, used as a concrete quotient label. -/
def zeroClass {α : Type*} [Fintype α] (D : α → α → ℝ) (i : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun j => D i j = 0)

end
end TropicalKernels
-- END SHARED DEFINITIONS Nugget

-- BEGIN SHARED DEFINITIONS Cube
namespace TropicalKernels
open scoped BigOperators
noncomputable section

/-- Paired half-coordinates turn the supremum distance into oscillation distance. -/
def cubeCoordinates (x : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![x 0 / ((2 : ℕ) : ℝ), -x 0 / ((2 : ℕ) : ℝ), x 1 / ((2 : ℕ) : ℝ), -x 1 / ((2 : ℕ) : ℝ), x 2 / ((2 : ℕ) : ℝ), -x 2 / ((2 : ℕ) : ℝ)]

def cubeDistance (x y : Fin 3 → ℝ) : ℝ :=
  max |x 0 - y 0| (max |x 1 - y 1| |x 2 - y 2|)

def cubeIndex {q : ℕ} (k : Fin q) : Fin 6 :=
  if hk : k.val < 6 then ⟨k.val, hk⟩ else ⟨0, Nat.zero_lt_succ 5⟩

def cubeHeights {q : ℕ} (x : Fin 3 → ℝ) (R : ℝ) (k : Fin q) : ℝ :=
  (R + 1) * ((k.val : ℝ) + 1) + R + cubeCoordinates x (cubeIndex k)

def cubeRadius {α : Type*} [Fintype α] (x : α → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ k, |x i k|

end
end TropicalKernels
-- END SHARED DEFINITIONS Cube

open scoped BigOperators

namespace TropicalKernelsChallenge
open TropicalKernels
noncomputable section

theorem finite_metric_caterpillar_embedding {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → α → ℝ) (hD : MetricArray D) :
    (∀ i, StrictUltrametric (caterpillar (embeddedHeights D (radius D) i))) ∧
    ∀ i j, tropicalDist (caterpillar (embeddedHeights D (radius D) i))
      (caterpillar (embeddedHeights D (radius D) j)) = D i j := by
  sorry

theorem normalize_strict_heights {q : ℕ} (h : Fin q → ℝ) (hh : StrictHeights h)
    (a : Fin q) (C : ℝ) (hC : h a ≤ C) :
    StrictHeights (fun k => h k - h a + C) ∧ (h a - h a + C = C) := by
  sorry

theorem normalization_preserves_distance {q : ℕ} (h g : Fin q → ℝ)
    (a : Fin q) (C : ℝ) :
    tropicalDist (caterpillar (fun k => h k - h a + C))
      (caterpillar (fun k => g k - g a + C)) =
        tropicalDist (caterpillar h) (caterpillar g) := by
  sorry

theorem bipartite_metric (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    MetricArray (bipartiteDist m r) := by
  sorry

theorem bipartite_weight_zero (m : ℕ) :
    (∑ i : Fin 2 × Fin m, bipartiteWeight m i) = 0 := by
  sorry

theorem bipartite_radial_quadratic (m : ℕ) (r : ℝ) (ψ : ℝ → ℝ) :
    qform (fun i j => ψ (bipartiteDist m r i j)) (bipartiteWeight m) =
      2 * (m : ℝ) * (ψ 0 + ((m : ℝ) - 1) * ψ (2 * r) - (m : ℝ) * ψ r) := by
  sorry

theorem radial_drop_threshold (m : ℕ) (hm : 0 < m) (a b c : ℝ)
    (hbc : c < b) (hbound : (a - c) / (b - c) < m) :
    2 * (m : ℝ) * (a + ((m : ℝ) - 1) * c - (m : ℝ) * b) < 0 := by
  sorry

theorem two_scale_metric (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ 2 * b) :
    MetricArray (twoScaleDist m a b) := by
  sorry

theorem two_scale_radial_quadratic (m : ℕ) (a b : ℝ) (ψ : ℝ → ℝ) :
    qform (fun i j => ψ (twoScaleDist m a b i j)) (bipartiteWeight m) =
      2 * (m : ℝ) * (ψ 0 + ((m : ℝ) - 1) * ψ a - (m : ℝ) * ψ b) := by
  sorry

theorem equality_kernel_gram {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (c : α → ℝ) :
    qform (fun i j => if f i = f j then 1 else 0) c =
      ∑ b : β, (∑ i : α, if f i = b then c i else 0) ^ 2 := by
  sorry

theorem metric_universal_nugget_iff (ψ : ℝ → ℝ) :
    MetricUniversalPSD ψ ↔
      0 ≤ ψ 1 ∧ ψ 1 ≤ ψ 0 ∧ ∀ r, 0 < r → ψ r = ψ 1 := by
  sorry

theorem caterpillar_universal_nugget_iff (ψ : ℝ → ℝ) :
    CaterpillarUniversalPSD ψ ↔
      0 ≤ ψ 1 ∧ ψ 1 ≤ ψ 0 ∧ ∀ r, 0 < r → ψ r = ψ 1 := by
  sorry

theorem universal_radial_constant (ψ : ℝ → ℝ) (hcont : ContinuousAt ψ 0)
    (hψ : CaterpillarUniversalPSD ψ) :
    0 ≤ ψ 0 ∧ ∀ r, 0 ≤ r → ψ r = ψ 0 := by
  sorry

theorem cube_certificate (x y : Fin 3 → ℝ) :
    SpanCertificate (cubeCoordinates x) (cubeCoordinates y) (cubeDistance x y) := by
  sorry

theorem finite_cube_caterpillar_embedding {α : Type*} [Fintype α]
    (x : α → Fin 3 → ℝ) (q : ℕ) (hq : 6 ≤ q) :
    (∀ i, StrictUltrametric (caterpillar (@cubeHeights q (x i) (cubeRadius x)))) ∧
    ∀ i j, tropicalDist (caterpillar (@cubeHeights q (x i) (cubeRadius x)))
      (caterpillar (@cubeHeights q (x j) (cubeRadius x))) = cubeDistance (x i) (x j) := by
  sorry

theorem no_universal_exponential (p lam : ℝ) (hp : 0 < p) (hlam : 0 < lam) :
    ¬ CaterpillarUniversalPSD (fun r => Real.exp (-lam * r ^ p)) := by
  sorry

theorem all_power_negative_type_failure (p : ℝ) (hp : 0 < p) :
    ∃ m : ℕ, 0 < m ∧
      0 < qform (fun i j => (bipartiteDist m 1 i j) ^ p) (bipartiteWeight m) := by
  sorry

theorem power_negative_type_threshold (p : ℝ) (hp : 0 < p) (m : ℕ)
    (hm : (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) < m) :
    0 < qform (fun i j => (bipartiteDist m 1 i j) ^ p) (bipartiteWeight m) := by
  sorry

theorem witness_certificate (i j : Fin 8) :
    SpanCertificate (witness i) (witness j) (witnessDistance i j) := by
  sorry

theorem witness_distance (i j : Fin 8) :
    tropicalDist (witness i) (witness j) = witnessDistance i j := by
  sorry

theorem witness_weight_zero : (∑ i : Fin 8, witnessWeight i) = 0 := by
  sorry

theorem witness_negative_type_quadratic : qform witnessDistance witnessWeight = 4 := by
  sorry

theorem witness_kernel_polynomial (q : ℝ) :
    qform (fun i j => q ^ witnessExponent i j) witnessWeight =
      2 * (q - 1) * (8 * q ^ 2 + 199 * q - 205) := by
  sorry

theorem witness_kernel_negative (q : ℝ) (hlo : 199 / 200 ≤ q) (hhi : q < 1) :
    qform (fun i j => q ^ witnessExponent i j) witnessWeight < 0 := by
  sorry

theorem witness_laplace_every_bandwidth (lam : ℝ) (hlam : 0 < lam) :
    qform (fun i j => Real.exp (-lam * tropicalDist
      (fun k => (1 / (1000 * lam)) * witness i k + 3 / (1000 * lam))
      (fun k => (1 / (1000 * lam)) * witness j k + 3 / (1000 * lam))))
        witnessWeight < 0 := by
  sorry

theorem witness_ultrametric (i : Fin 8) :
    Ultrametric ((fun k => witness i k + 3) ∘ edge4Index) ∧
      ∀ e : Edge 4, 0 < witness i (edge4Index e) + 3 := by
  sorry

theorem witness_laws_probability :
    (∀ i, 0 ≤ positiveLaw i) ∧ (∑ i, positiveLaw i) = 1 ∧
    (∀ i, 0 ≤ negativeLaw i) ∧ (∑ i, negativeLaw i) = 1 := by
  sorry

theorem witness_negative_energy : energy witnessDistance positiveLaw negativeLaw = -4 / 625 := by
  sorry

theorem binary_certificate (i j : Fin 8) :
    SpanCertificate (binaryWitness i) (binaryWitness j) (binaryDistance i j) := by
  sorry

theorem binary_distance (i j : Fin 8) :
    tropicalDist (binaryWitness i) (binaryWitness j) = binaryDistance i j := by
  sorry

theorem binary_witness_strict (i : Fin 8) :
    StrictUltrametric (binaryWitness i ∘ edge4Index) := by
  sorry

theorem binary_negative_type_quadratic :
    qform binaryDistance witnessWeight = 171 / 100 := by
  sorry

theorem binary_negative_energy : energy binaryDistance positiveLaw negativeLaw = -171 / 62500 := by
  sorry

theorem extended_binary_distance (n : ℕ) (hn : 4 ≤ n) (i j : Fin 8) :
    tropicalDist (@extendedBinary n i) (@extendedBinary n j) = binaryDistance i j := by
  sorry

theorem extended_binary_strict (n : ℕ) (hn : 4 ≤ n) (i : Fin 8) :
    StrictUltrametric (@extendedBinary n i) := by
  sorry

theorem all_taxa_binary_not_CND (n : ℕ) (hn : 4 ≤ n) :
    ¬ CND (fun i j => tropicalDist (@extendedBinary n i) (@extendedBinary n j)) := by
  sorry

theorem tripod_certificate (i j : Fin 4) :
    SpanCertificate (tripod i) (tripod j) (tripodDistance i j) := by
  sorry

theorem tripod_square_failure :
    (∑ i : Fin 4, tripodWeight i) = 0 ∧
    qform (fun i j => (tropicalDist (tripod i) (tripod j)) ^ 2) tripodWeight = 6 := by
  sorry

theorem tripod_positive_ultrametric :
    (∀ i k, 0 < tripod i k + 2) ∧ ∀ i,
      tripod i 0 + 2 ≤ max (tripod i 1 + 2) (tripod i 2 + 2) ∧
      tripod i 1 + 2 ≤ max (tripod i 0 + 2) (tripod i 2 + 2) ∧
      tripod i 2 + 2 ≤ max (tripod i 0 + 2) (tripod i 1 + 2) := by
  sorry

theorem centered_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) (a : ℝ) : centered (fun i => u i + a) = centered u := by
  sorry

theorem centered_projective_injective {ι : Type*} [Fintype ι] [Nonempty ι]
    (u v : ι → ℝ) :
    centered u = centered v ↔ ∃ a : ℝ, ∀ i, u i = v i + a := by
  sorry

theorem centered_permutation {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (e : ι ≃ ι) : centered (u ∘ e) = centered u ∘ e := by
  sorry

end
end TropicalKernelsChallenge
