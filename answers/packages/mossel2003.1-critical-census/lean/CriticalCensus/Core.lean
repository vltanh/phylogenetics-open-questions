import Mathlib

namespace CriticalCensus

noncomputable section

open scoped BigOperators
open MeasureTheory

abbrev Counts (q : ℕ) := Fin q → ℕ
abbrev Channel (q : ℕ) := Matrix (Fin q) (Fin q) ℝ
abbrev Vector (d : ℕ) := Fin d → ℝ
abbrev MatrixR (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev IntegerVector (d : ℕ) := Fin d → ℤ

def rowStochastic {q : ℕ} (M : Channel q) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, (∑ j, M i j) = 1)

def primitive {q : ℕ} (M : Channel q) : Prop :=
  ∃ h : ℕ, 0 < h ∧ ∀ i j, 0 < (M ^ h) i j

def stationary {q : ℕ} (M : Channel q) (π : Fin q → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧ (∀ j, (∑ i, π i * M i j) = π j)

def countGrid (q bound : ℕ) : Finset (Counts q) :=
  Finset.univ.image (fun c : Fin q → Fin (bound + 1) => fun i => (c i).val)

def unitCount {q : ℕ} (i : Fin q) : Counts q :=
  fun j => if j = i then 1 else 0

def convolve {q : ℕ} (bound : ℕ) (left right : Counts q → ℝ) (c : Counts q) : ℝ := by
  classical
  exact ∑ x ∈ countGrid q bound, if x ≤ c then left x * right (c - x) else 0

def repeatedMass {q : ℕ} (bound : ℕ) (law : Counts q → ℝ) : ℕ → Counts q → ℝ
  | 0, c => if c = 0 then 1 else 0
  | m + 1, c => convolve bound law (repeatedMass bound law m) c

def censusMass {q : ℕ} (b : ℕ) (M : Channel q) : ℕ → Fin q → Counts q → ℝ
  | 0, i, c => if c = unitCount i then 1 else 0
  | n + 1, i, c =>
    repeatedMass (b ^ n) (fun x => ∑ j, M i j * censusMass b M n j x) b c

def censusTV {q : ℕ} (b : ℕ) (M : Channel q) (n : ℕ) (i j : Fin q) : ℝ :=
  (∑ c ∈ countGrid q (b ^ n), |censusMass b M n i c - censusMass b M n j c|) / 2

def dot {d : ℕ} (x y : Vector d) : ℝ :=
  ∑ i, x i * y i

def quadratic {d : ℕ} (G : MatrixR d) (v : Vector d) : ℝ :=
  dot v (G.mulVec v)

def loewner {d : ℕ} (F G : MatrixR d) : Prop :=
  ∀ v, quadratic F v ≤ quadratic G v

def positiveDefinite {d : ℕ} (G : MatrixR d) : Prop :=
  ∀ v : Vector d, v ≠ 0 → 0 < quadratic G v

def eigenPair {d : ℕ} (A : MatrixR d) (ζ : ℂ) (v : Fin d → ℂ) : Prop :=
  v ≠ 0 ∧ (A.map Complex.ofReal).mulVec v = fun i => ζ * v i

def controlledSpectrum {d : ℕ} (A : MatrixR d) : Prop :=
  ∀ (ζ : ℂ) (v : Fin d → ℂ), eigenPair A ζ v → ‖ζ‖ ≤ 1

def reducedMean {d : ℕ} (b : ℕ) (M : Channel (d + 1)) : MatrixR d :=
  fun i j => Real.sqrt b *
    (M j.castSucc i.castSucc - M (Fin.last d) i.castSucc)

def initialShift {d : ℕ} (π : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : Vector d :=
  fun j => (if j.castSucc = i then 1 else 0) - π j.castSucc

def innovationCovariance {d : ℕ} (M : Channel (d + 1))
    (π : Fin (d + 1) → ℝ) : MatrixR d :=
  fun i j => ∑ a, π a *
    ((if i = j then M a i.castSucc else 0) - M a i.castSucc * M a j.castSucc)

def gramian {d : ℕ} (A W : MatrixR d) (n : ℕ) : MatrixR d :=
  ∑ j ∈ Finset.range n, A ^ j * W * (A ^ j).transpose

def normalCDF (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Iic t, Real.exp (-(x ^ 2) / 2)

def gaussianProfile {d : ℕ} (b : ℕ) (M : Channel (d + 1))
    (π : Fin (d + 1) → ℝ) (n : ℕ) (i j : Fin (d + 1)) : ℝ :=
  let A := reducedMean b M
  let G := gramian A (innovationCovariance M π) n
  let shift := (A ^ n).mulVec (initialShift π i - initialShift π j)
  2 * normalCDF (Real.sqrt (quadratic G⁻¹ shift) / 2) - 1

def projectedCounts {d : ℕ} (B : MatrixR d) (c : Counts (d + 1)) : Vector d :=
  B.mulVec (fun j => (c j.castSucc : ℝ))

def integerGrid (d : ℕ) : Set (Vector d) :=
  Set.range (fun z : IntegerVector d => fun i => (z i : ℝ))

def supportInBasis {d : ℕ} (b : ℕ) (M : Channel (d + 1)) (H : ℕ)
    (B : MatrixR d) (i : Fin (d + 1)) : Set (Vector d) :=
  {x | ∃ c : Counts (d + 1), 0 < censusMass b M H i c ∧ projectedCounts B c = x}

def latticeBasisAt {d : ℕ} (b : ℕ) (M : Channel (d + 1)) (H : ℕ)
    (B : MatrixR d) : Prop :=
  Function.Bijective B.mulVec ∧
  ∀ i, 0 ∈ supportInBasis b M H B i ∧
    (AddSubgroup.closure (supportInBasis b M H B i) : Set (Vector d)) = integerGrid d

def characteristic {d : ℕ} (b : ℕ) (M : Channel (d + 1)) (n : ℕ)
    (B : MatrixR d) (i : Fin (d + 1)) (t : Vector d) : ℂ :=
  ∑ c ∈ countGrid (d + 1) (b ^ n), (censusMass b M n i c : ℂ) *
    Complex.exp (Complex.I * (dot t (projectedCounts B c) : ℂ))

def arrayMass {q : ℕ} (b h : ℕ) (M : Channel q) : List (Fin q) → Counts q → ℝ
  | [], c => if c = 0 then 1 else 0
  | i :: rest, c =>
    convolve (b ^ h) (censusMass b M h i) (arrayMass b h M rest) c

def normalizedPosition {d : ℕ} (b n : ℕ) (B : MatrixR d)
    (π : Fin (d + 1) → ℝ) (c : Counts (d + 1)) : Vector d :=
  fun i => (projectedCounts B c i - (b : ℝ) ^ n * B.mulVec (fun j => π j.castSucc) i) /
    (Real.sqrt b) ^ n

def finiteMean {q d : ℕ} (bound : ℕ) (law : Counts q → ℝ)
    (position : Counts q → Vector d) : Vector d :=
  fun i => ∑ c ∈ countGrid q bound, law c * position c i

def finiteCovariance {q d : ℕ} (bound : ℕ) (law : Counts q → ℝ)
    (position : Counts q → Vector d) : MatrixR d :=
  let mean := finiteMean bound law position
  fun i j => ∑ c ∈ countGrid q bound, law c *
    (position c i - mean i) * (position c j - mean j)

def arrayOnLattice {q d : ℕ} (bound : ℕ) (law : Counts q → ℝ)
    (position : Counts q → Vector d) (z : IntegerVector d) : ℝ := by
  classical
  exact ∑ c ∈ countGrid q bound,
    if position c = (fun i => (z i : ℝ)) then law c else 0

def gaussianDensity {d : ℕ} (u : Vector d) (G : MatrixR d) (x : Vector d) : ℝ :=
  Real.exp (-quadratic G⁻¹ (x - u) / 2) /
    Real.sqrt ((2 * Real.pi) ^ d * G.det)

def roundingCell {d : ℕ} (b n : ℕ) (B : MatrixR d)
    (π : Fin (d + 1) → ℝ) (z : IntegerVector d) : Set (Vector d) :=
  {x | ∀ i, (z i : ℝ) - 1 / 2 ≤
      (Real.sqrt b) ^ n * x i + (b : ℝ) ^ n * B.mulVec (fun j => π j.castSucc) i ∧
    (Real.sqrt b) ^ n * x i + (b : ℝ) ^ n * B.mulVec (fun j => π j.castSucc) i <
      (z i : ℝ) + 1 / 2}

def roundedGaussian {d : ℕ} (b n : ℕ) (B : MatrixR d) (π : Fin (d + 1) → ℝ)
    (u : Vector d) (G : MatrixR d) (z : IntegerVector d) : ℝ :=
  ∫ x in roundingCell b n B π z, gaussianDensity u G x

def latticeTV {d : ℕ} (left right : IntegerVector d → ℝ) : ℝ :=
  (∑' z : IntegerVector d, |left z - right z|) / 2

def countSize {q : ℕ} (c : Counts q) : ℕ := ∑ i, c i

def absorbingCounts (k : ℕ) : Counts 2 := fun j => if j = 1 then k else 0

def erasure (p : ℝ) : Channel 2 :=
  fun i j => if i = 0 then (if j = 0 then p else 1 - p) else (if j = 0 then 0 else 1)

def extinctionIterate (b : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - p + p * extinctionIterate b p n) ^ b

end

end CriticalCensus
