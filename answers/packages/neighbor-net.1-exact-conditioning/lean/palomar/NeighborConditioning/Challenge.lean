module
public import Mathlib

@[expose] public noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace NeighborConditioningChallenge

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def secondCompound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Pair n) (Pair n) ℂ := fun p q =>
  M p.1.1 q.1.1 * M p.1.2 q.1.2 - M p.1.1 q.1.2 * M p.1.2 q.1.1

def C (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  (if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0) +
    (if i.val + 1 = n ∧ j.val = 0 then 1 else 0)

def B (n : ℕ) : Matrix (Pair n) (Pair n) ℂ :=
  (1 / 2 : ℂ) • secondCompound (C n)

def splitSign {n : ℕ} (s : Pair n) (x : Fin n) : ℂ :=
  if s.1.1 < x ∧ x ≤ s.1.2 then 1 else -1

def splitDistance {n : ℕ} (s : Pair n) (x y : Fin n) : ℂ :=
  (1 - splitSign s x * splitSign s y) / 2

def A (n : ℕ) : Matrix (Pair n) (Pair n) ℂ :=
  fun p s => splitDistance s p.1.1 p.1.2

def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

def mixed {n : ℕ} (hn : 0 < n) (D : Fin n → Fin n → ℂ) (p : Pair n) : ℂ :=
  (D p.1.1 p.1.2 + D (next hn p.1.1) (next hn p.1.2) -
    D p.1.1 (next hn p.1.2) - D (next hn p.1.1) p.1.2) / 2

def delta {n : ℕ} (x y : Fin n) : ℂ := if x = y then 1 else 0

def pairBasis {n : ℕ} (q : Pair n) (x y : Fin n) : ℂ :=
  delta x q.1.1 * delta y q.1.2 + delta x q.1.2 * delta y q.1.1

def alternatingBasis {n : ℕ} (q : Pair n) (x y : Fin n) : ℂ :=
  delta x q.1.1 * delta y q.1.2 - delta x q.1.2 * delta y q.1.1

def realC (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0) +
    (if i.val + 1 = n ∧ j.val = 0 then 1 else 0)

def realB (n : ℕ) : Matrix (Pair n) (Pair n) ℝ := fun p q =>
  (1 / 2 : ℝ) *
    (realC n p.1.1 q.1.1 * realC n p.1.2 q.1.2 -
      realC n p.1.1 q.1.2 * realC n p.1.2 q.1.1)

def realA (n : ℕ) : Matrix (Pair n) (Pair n) ℝ := fun p s =>
  if (s.1.1 < p.1.1 ∧ p.1.1 ≤ s.1.2) ↔
      (s.1.1 < p.1.2 ∧ p.1.2 ≤ s.1.2) then 0 else 1

def antiRoot (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / (n : ℂ))

def frequency {n : ℕ} (k : Fin n) : ℂ := antiRoot n ^ (2 * k.val + 1)

def fourier (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => frequency k ^ i.val

def pairFourier (n : ℕ) : Matrix (Pair n) (Pair n) ℂ :=
  (n : ℂ)⁻¹ • secondCompound (fourier n)

def eigenB {n : ℕ} (p : Pair n) : ℂ :=
  (1 - frequency p.1.1) * (1 - frequency p.1.2) / 2

def theta (n : ℕ) : ℝ := Real.pi / (2 * (n : ℝ))

def angle {n : ℕ} (k : Fin n) : ℝ := (2 * (k.val : ℝ) + 1) * theta n

def singularB {n : ℕ} (p : Pair n) : ℝ :=
  2 * Real.sin (angle p.1.1) * Real.sin (angle p.1.2)

def minimumB (n : ℕ) : ℝ := 1 - Real.cos (Real.pi / (n : ℝ))

def conditionNumber (n : ℕ) : ℝ := ‖A n‖ * ‖B n‖

namespace Certificates

variable {I J : Type*} [Fintype I] [Fintype J]

def sqNorm (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

def loss (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) : ℝ :=
  sqNorm (M.mulVec w - d) / 2

def gradient (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) : I → ℝ :=
  M.transpose.mulVec (M.mulVec w - d)

def feasible (w : I → ℝ) : Prop := ∀ i, 0 ≤ w i

def kkt (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) : Prop :=
  feasible w ∧ feasible (gradient M d w) ∧ ∀ i, w i * gradient M d w i = 0

def dualGap (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) (y : J → ℝ) : ℝ :=
  loss M d w + sqNorm y / 2 + d ⬝ᵥ y

def columnSq (M : Matrix J I ℝ) (i : I) : ℝ := ∑ j, M j i ^ 2

def complexVec (x : I → ℝ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => (x i : ℂ))

def recover (N : Matrix I I ℝ) (d s : I → ℝ) : I → ℝ :=
  N.mulVec d + (N * N.transpose).mulVec s

end Certificates
end NeighborConditioningChallenge

namespace NeighborConditioningChallenge

theorem splitDistance_is_separation {n : ℕ} (s : Pair n) (x y : Fin n) :
    splitDistance s x y =
      if (s.1.1 < x ∧ x ≤ s.1.2) ↔ (s.1.1 < y ∧ y ≤ s.1.2) then 0 else 1 := by
  sorry

theorem B_eq_mixed_basis {n : ℕ} (hn : 0 < n) (p q : Pair n) :
    B n p q = mixed hn (pairBasis q) p := by
  sorry

theorem B_mul_A {n : ℕ} (hn : 0 < n) : B n * A n = 1 := by
  sorry

theorem A_mul_B {n : ℕ} (hn : 0 < n) : A n * B n = 1 := by
  sorry

theorem realB_mul_realA {n : ℕ} (hn : 0 < n) : realB n * realA n = 1 := by
  sorry

theorem realA_mul_realB {n : ℕ} (hn : 0 < n) : realA n * realB n = 1 := by
  sorry

theorem secondCompound_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    secondCompound (M * N) = secondCompound M * secondCompound N := by
  sorry

theorem B_diagonalization {n : ℕ} (hn : 0 < n) :
    B n = pairFourier n * Matrix.diagonal eigenB * (pairFourier n)ᴴ := by
  sorry

theorem A_diagonalization {n : ℕ} (hn : 0 < n) :
    A n = pairFourier n * Matrix.diagonal (fun p => (eigenB p)⁻¹) * (pairFourier n)ᴴ := by
  sorry

theorem complete_singular_diagonalization {n : ℕ} (hn : 0 < n) :
    pairFourier n ∈ unitary (Matrix (Pair n) (Pair n) ℂ) ∧
    (pairFourier n)ᴴ * ((B n)ᴴ * B n) * pairFourier n =
      Matrix.diagonal (fun p : Pair n => (singularB p ^ 2 : ℂ)) ∧
    (∀ p : Pair n, 0 < singularB p) := by
  sorry

theorem norm_A_exact {n : ℕ} (hn : 2 ≤ n) :
    ‖A n‖ = 1 / (1 - Real.cos (Real.pi / (n : ℝ))) := by
  sorry

theorem norm_B_exact_even {m : ℕ} (hm : 0 < m) :
    ‖B (2 * m)‖ = 1 + Real.cos (Real.pi / (2 * m : ℝ)) := by
  sorry

theorem norm_B_exact_odd {m : ℕ} (hm : 0 < m) :
    ‖B (2 * m + 1)‖ = 2 * Real.cos (Real.pi / (2 * m + 1 : ℝ)) := by
  sorry

theorem conditionNumber_even {m : ℕ} (hm : 0 < m) :
    conditionNumber (2 * m) =
      2 / (1 - Real.cos (Real.pi / (2 * m : ℝ))) - 1 := by
  sorry

theorem conditionNumber_odd {m : ℕ} (hm : 0 < m) :
    conditionNumber (2 * m + 1) =
      2 / (1 - Real.cos (Real.pi / (2 * m + 1 : ℝ))) - 2 := by
  sorry

namespace Certificates

variable {I J : Type*} [Fintype I] [Fintype J]

theorem primal_dual_identity (M : Matrix J I ℝ) (d : J → ℝ)
    (w : I → ℝ) (y : J → ℝ) :
    dualGap M d w y = sqNorm (M.mulVec w - d - y) / 2 + w ⬝ᵥ M.transpose.mulVec y := by
  sorry

theorem weak_duality (M : Matrix J I ℝ) (d : J → ℝ)
    {w : I → ℝ} {y : J → ℝ} (hw : feasible w)
    (hy : feasible (M.transpose.mulVec y)) : 0 ≤ dualGap M d w y := by
  sorry

theorem kkt_optimal (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} (hw : kkt M d w) (hz : feasible z) :
    loss M d w + sqNorm (M.mulVec (z-w))/2 ≤ loss M d z := by
  sorry

theorem objective_gap_bound (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hz : feasible z)
    (hy : feasible (M.transpose.mulVec y)) :
    loss M d w - loss M d z ≤ dualGap M d w y := by
  sorry

theorem fitted_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) :
    sqNorm (M.mulVec (w-z)) ≤ 2 * dualGap M d w y := by
  sorry

theorem coefficient_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} {mu : ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y))
    (hcurv : ∀ h : I → ℝ, mu * sqNorm h ≤ sqNorm (M.mulVec h)) :
    mu * sqNorm (w-z) ≤ 2 * dualGap M d w y := by
  sorry

theorem dual_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) :
    sqNorm (y - (M.mulVec z-d)) ≤ 2 * dualGap M d w y := by
  sorry

theorem safe_screen (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) (i : I)
    (hs : 0 < M.transpose.mulVec y i)
    (hstrict : 2 * dualGap M d w y * columnSq M i < (M.transpose.mulVec y i)^2) :
    z i = 0 := by
  sorry

theorem circular_dual_feasible {n : ℕ} (hn : 0 < n)
    (s : Pair n → ℝ) (hs : feasible s) :
    (realA n).transpose.mulVec ((realB n).transpose.mulVec s) = s ∧
      feasible ((realA n).transpose.mulVec ((realB n).transpose.mulVec s)) := by
  sorry

theorem fitted_nonexpansive (M : Matrix J I ℝ) (d e : J → ℝ)
    {w z : I → ℝ} (hw : kkt M d w) (hz : kkt M e z) :
    sqNorm (M.mulVec (w-z)) ≤ sqNorm (d-e) := by
  sorry

theorem coefficient_stability (M : Matrix J I ℝ) (d e : J → ℝ)
    {w z : I → ℝ} {mu : ℝ} (hw : kkt M d w) (hz : kkt M e z)
    (hcurv : ∀ h : I → ℝ, mu * sqNorm h ≤ sqNorm (M.mulVec h)) :
    mu * sqNorm (w-z) ≤ sqNorm (d-e) := by
  sorry

theorem circular_inverse_energy (n : ℕ) (x : Pair n → ℝ) :
    sqNorm ((realB n).mulVec x) ≤ ‖B n‖ ^ 2 * sqNorm x := by
  sorry

theorem circular_lower_energy {n : ℕ} (hn : 0 < n) (x : Pair n → ℝ) :
    sqNorm x ≤ ‖B n‖ ^ 2 * sqNorm ((realA n).mulVec x) := by
  sorry

theorem circular_coefficient_error {n : ℕ} (hn : 0 < n) (d : Pair n → ℝ)
    {w z y : Pair n → ℝ} (hw : feasible w) (hz : kkt (realA n) d z)
    (hy : feasible ((realA n).transpose.mulVec y)) :
    sqNorm (w-z) ≤ 2 * ‖B n‖ ^ 2 * dualGap (realA n) d w y := by
  sorry

theorem circular_coefficient_stability {n : ℕ} (hn : 0 < n)
    (d e : Pair n → ℝ) {w z : Pair n → ℝ}
    (hw : kkt (realA n) d w) (hz : kkt (realA n) e z) :
    sqNorm (w-z) ≤ ‖B n‖ ^ 2 * sqNorm (d-e) := by
  sorry

theorem loss_min_kkt [DecidableEq I] (M : Matrix J I ℝ) (d : J → ℝ)
    {w : I → ℝ} (hw : feasible w)
    (hmin : ∀ v, feasible v → loss M d w ≤ loss M d v) : kkt M d w := by
  sorry

theorem inverse_kkt_exists [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) : ∃ z, kkt M d z := by
  sorry

theorem safe_positive [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {w z y : I → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) (i : I)
    (hstrict : 2 * dualGap M d w y * sqNorm (N i) < w i ^ 2) :
    0 < z i ∧ gradient M d z i = 0 := by
  sorry

theorem recover_gradient [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d z : I → ℝ) : recover N d (gradient M d z) = z := by
  sorry

theorem recover_injective [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {s t : I → ℝ}
    (hd : (s - t) ⬝ᵥ (recover N d s - recover N d t) ≤ 0) : s = t := by
  sorry

theorem restricted_unique [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) (Z F : Set I) {s t : I → ℝ}
    (hs : ∀ i, i ∉ Z → s i = 0) (ht : ∀ i, i ∉ Z → t i = 0)
    (hsZ : ∀ i ∈ Z, (i ∈ F → recover N d s i = 0) ∧
      (i ∉ F → 0 ≤ s i ∧ 0 ≤ recover N d s i ∧ s i * recover N d s i = 0))
    (htZ : ∀ i ∈ Z, (i ∈ F → recover N d t i = 0) ∧
      (i ∉ F → 0 ≤ t i ∧ 0 ≤ recover N d t i ∧ t i * recover N d t i = 0)) :
    s = t := by
  sorry

theorem assemble_blocks {T : Type*} (N : Matrix I I ℝ) (d : I → ℝ)
    (Z F : Set I) (block : I → T) (part : T → I → ℝ) (s : I → ℝ)
    (hcut : ∀ i ∈ Z, ∀ j ∈ Z, block i ≠ block j → (N * N.transpose) i j = 0)
    (hout : ∀ i, i ∉ Z → s i = 0)
    (hpart : ∀ a i, i ∉ Z → part a i = 0)
    (hjoin : ∀ i ∈ Z, s i = part (block i) i)
    (hvalid : ∀ i ∈ Z, (i ∈ F → recover N d (part (block i)) i = 0) ∧
      (i ∉ F → 0 ≤ part (block i) i ∧ 0 ≤ recover N d (part (block i)) i ∧
      part (block i) i * recover N d (part (block i)) i = 0)) :
    ∀ i ∈ Z, (i ∈ F → recover N d s i = 0) ∧
      (i ∉ F → 0 ≤ s i ∧ 0 ≤ recover N d s i ∧ s i * recover N d s i = 0) := by
  sorry

theorem screened_recovery [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {w y : I → ℝ} (hw : feasible w) (hy : feasible (M.transpose.mulVec y))
    (Z : Set I) (hpos : ∀ i, i ∉ Z → 2 * dualGap M d w y * sqNorm (N i) < w i ^ 2)
    (F : Set I) (hzero : ∀ i ∈ F, 0 < M.transpose.mulVec y i ∧
      2 * dualGap M d w y * columnSq M i < (M.transpose.mulVec y i)^2)
    (s : I → ℝ) (hs : ∀ i, i ∉ Z → s i = 0)
    (hsZ : ∀ i ∈ Z, (i ∈ F → recover N d s i = 0) ∧
      (i ∉ F → 0 ≤ s i ∧ 0 ≤ recover N d s i ∧ s i * recover N d s i = 0)) :
    kkt M d (recover N d s) ∧ gradient M d (recover N d s) = s ∧
      ∀ v, feasible v → loss M d v ≤ loss M d (recover N d s) → v = recover N d s := by
  sorry

theorem face_unique [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) (F : Set I) {s t : I → ℝ}
    (hs : ∀ i, i ∉ F → s i = 0) (ht : ∀ i, i ∉ F → t i = 0)
    (hsF : ∀ i ∈ F, recover N d s i = 0) (htF : ∀ i ∈ F, recover N d t i = 0) :
    s = t := by
  sorry

theorem exact_face_exists [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {w y : I → ℝ} (hw : feasible w) (hy : feasible (M.transpose.mulVec y))
    (Z : Set I) (hpos : ∀ i, i ∉ Z → 2 * dualGap M d w y * sqNorm (N i) < w i ^ 2)
    (C : Set I) (_hCZ : C ⊆ Z)
    (hcut : ∀ i ∈ C, ∀ j ∈ Z, j ∉ C → (N * N.transpose) i j = 0) :
    ∃ (F : Set I) (s : I → ℝ), F ⊆ C ∧
      (∀ i ∈ C, 0 < M.transpose.mulVec y i →
        2 * dualGap M d w y * columnSq M i < (M.transpose.mulVec y i)^2 → i ∈ F) ∧
      (∀ i, i ∉ F → s i = 0) ∧ (∀ i ∈ F, recover N d s i = 0) ∧
      feasible s ∧ ∀ i ∈ C, 0 ≤ recover N d s i := by
  sorry

end Certificates

end NeighborConditioningChallenge
