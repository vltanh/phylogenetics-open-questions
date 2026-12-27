module
public import NeighborConditioning.Main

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
  exact NeighborConditioning.splitDistance_is_separation s x y

theorem B_eq_mixed_basis {n : ℕ} (hn : 0 < n) (p q : Pair n) :
    B n p q = mixed hn (pairBasis q) p := by
  exact NeighborConditioning.B_eq_mixed_basis hn p q

theorem B_mul_A {n : ℕ} (hn : 0 < n) : B n * A n = 1 := by
  exact NeighborConditioning.B_mul_A hn

theorem A_mul_B {n : ℕ} (hn : 0 < n) : A n * B n = 1 := by
  exact NeighborConditioning.A_mul_B hn

theorem realB_mul_realA {n : ℕ} (hn : 0 < n) : realB n * realA n = 1 := by
  exact NeighborConditioning.realB_mul_realA hn

theorem realA_mul_realB {n : ℕ} (hn : 0 < n) : realA n * realB n = 1 := by
  exact NeighborConditioning.realA_mul_realB hn

theorem secondCompound_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    secondCompound (M * N) = secondCompound M * secondCompound N := by
  exact NeighborConditioning.secondCompound_mul M N

theorem B_diagonalization {n : ℕ} (hn : 0 < n) :
    B n = pairFourier n * Matrix.diagonal eigenB * (pairFourier n)ᴴ := by
  exact NeighborConditioning.B_diagonalization hn

theorem A_diagonalization {n : ℕ} (hn : 0 < n) :
    A n = pairFourier n * Matrix.diagonal (fun p => (eigenB p)⁻¹) * (pairFourier n)ᴴ := by
  exact NeighborConditioning.A_diagonalization hn

theorem complete_singular_diagonalization {n : ℕ} (hn : 0 < n) :
    pairFourier n ∈ unitary (Matrix (Pair n) (Pair n) ℂ) ∧
    (pairFourier n)ᴴ * ((B n)ᴴ * B n) * pairFourier n =
      Matrix.diagonal (fun p : Pair n => (singularB p ^ 2 : ℂ)) ∧
    (∀ p : Pair n, 0 < singularB p) := by
  exact NeighborConditioning.complete_singular_diagonalization hn

theorem norm_A_exact {n : ℕ} (hn : 2 ≤ n) :
    ‖A n‖ = 1 / (1 - Real.cos (Real.pi / (n : ℝ))) := by
  exact NeighborConditioning.norm_A_exact hn

theorem norm_B_exact_even {m : ℕ} (hm : 0 < m) :
    ‖B (2 * m)‖ = 1 + Real.cos (Real.pi / (2 * m : ℝ)) := by
  exact NeighborConditioning.norm_B_exact_even hm

theorem norm_B_exact_odd {m : ℕ} (hm : 0 < m) :
    ‖B (2 * m + 1)‖ = 2 * Real.cos (Real.pi / (2 * m + 1 : ℝ)) := by
  exact NeighborConditioning.norm_B_exact_odd hm

theorem conditionNumber_even {m : ℕ} (hm : 0 < m) :
    conditionNumber (2 * m) =
      2 / (1 - Real.cos (Real.pi / (2 * m : ℝ))) - 1 := by
  exact NeighborConditioning.conditionNumber_even hm

theorem conditionNumber_odd {m : ℕ} (hm : 0 < m) :
    conditionNumber (2 * m + 1) =
      2 / (1 - Real.cos (Real.pi / (2 * m + 1 : ℝ))) - 2 := by
  exact NeighborConditioning.conditionNumber_odd hm

namespace Certificates

variable {I J : Type*} [Fintype I] [Fintype J]

theorem primal_dual_identity (M : Matrix J I ℝ) (d : J → ℝ)
    (w : I → ℝ) (y : J → ℝ) :
    dualGap M d w y = sqNorm (M.mulVec w - d - y) / 2 + w ⬝ᵥ M.transpose.mulVec y := by
  exact NeighborConditioning.Certificates.primal_dual_identity M d w y

theorem weak_duality (M : Matrix J I ℝ) (d : J → ℝ)
    {w : I → ℝ} {y : J → ℝ} (hw : feasible w)
    (hy : feasible (M.transpose.mulVec y)) : 0 ≤ dualGap M d w y := by
  exact NeighborConditioning.Certificates.weak_duality M d hw hy

theorem kkt_optimal (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} (hw : kkt M d w) (hz : feasible z) :
    loss M d w + sqNorm (M.mulVec (z-w))/2 ≤ loss M d z := by
  exact NeighborConditioning.Certificates.kkt_optimal M d hw hz

theorem objective_gap_bound (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hz : feasible z)
    (hy : feasible (M.transpose.mulVec y)) :
    loss M d w - loss M d z ≤ dualGap M d w y := by
  exact NeighborConditioning.Certificates.objective_gap_bound M d hz hy

theorem fitted_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) :
    sqNorm (M.mulVec (w-z)) ≤ 2 * dualGap M d w y := by
  exact NeighborConditioning.Certificates.fitted_error_certificate M d hw hz hy

theorem coefficient_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} {mu : ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y))
    (hcurv : ∀ h : I → ℝ, mu * sqNorm h ≤ sqNorm (M.mulVec h)) :
    mu * sqNorm (w-z) ≤ 2 * dualGap M d w y := by
  exact NeighborConditioning.Certificates.coefficient_error_certificate M d hw hz hy hcurv

theorem dual_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) :
    sqNorm (y - (M.mulVec z-d)) ≤ 2 * dualGap M d w y := by
  exact NeighborConditioning.Certificates.dual_error_certificate M d hw hz hy

theorem safe_screen (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) (i : I)
    (hs : 0 < M.transpose.mulVec y i)
    (hstrict : 2 * dualGap M d w y * columnSq M i < (M.transpose.mulVec y i)^2) :
    z i = 0 := by
  exact NeighborConditioning.Certificates.safe_screen M d hw hz hy i hs hstrict

theorem circular_dual_feasible {n : ℕ} (hn : 0 < n)
    (s : Pair n → ℝ) (hs : feasible s) :
    (realA n).transpose.mulVec ((realB n).transpose.mulVec s) = s ∧
      feasible ((realA n).transpose.mulVec ((realB n).transpose.mulVec s)) := by
  exact NeighborConditioning.Certificates.circular_dual_feasible hn s hs

theorem fitted_nonexpansive (M : Matrix J I ℝ) (d e : J → ℝ)
    {w z : I → ℝ} (hw : kkt M d w) (hz : kkt M e z) :
    sqNorm (M.mulVec (w-z)) ≤ sqNorm (d-e) := by
  exact NeighborConditioning.Certificates.fitted_nonexpansive M d e hw hz

theorem coefficient_stability (M : Matrix J I ℝ) (d e : J → ℝ)
    {w z : I → ℝ} {mu : ℝ} (hw : kkt M d w) (hz : kkt M e z)
    (hcurv : ∀ h : I → ℝ, mu * sqNorm h ≤ sqNorm (M.mulVec h)) :
    mu * sqNorm (w-z) ≤ sqNorm (d-e) := by
  exact NeighborConditioning.Certificates.coefficient_stability M d e hw hz hcurv

theorem circular_inverse_energy (n : ℕ) (x : Pair n → ℝ) :
    sqNorm ((realB n).mulVec x) ≤ ‖B n‖ ^ 2 * sqNorm x := by
  exact NeighborConditioning.Certificates.circular_inverse_energy n x

theorem circular_lower_energy {n : ℕ} (hn : 0 < n) (x : Pair n → ℝ) :
    sqNorm x ≤ ‖B n‖ ^ 2 * sqNorm ((realA n).mulVec x) := by
  exact NeighborConditioning.Certificates.circular_lower_energy hn x

theorem circular_coefficient_error {n : ℕ} (hn : 0 < n) (d : Pair n → ℝ)
    {w z y : Pair n → ℝ} (hw : feasible w) (hz : kkt (realA n) d z)
    (hy : feasible ((realA n).transpose.mulVec y)) :
    sqNorm (w-z) ≤ 2 * ‖B n‖ ^ 2 * dualGap (realA n) d w y := by
  exact NeighborConditioning.Certificates.circular_coefficient_error hn d hw hz hy

theorem circular_coefficient_stability {n : ℕ} (hn : 0 < n)
    (d e : Pair n → ℝ) {w z : Pair n → ℝ}
    (hw : kkt (realA n) d w) (hz : kkt (realA n) e z) :
    sqNorm (w-z) ≤ ‖B n‖ ^ 2 * sqNorm (d-e) := by
  exact NeighborConditioning.Certificates.circular_coefficient_stability hn d e hw hz

theorem loss_min_kkt [DecidableEq I] (M : Matrix J I ℝ) (d : J → ℝ)
    {w : I → ℝ} (hw : feasible w)
    (hmin : ∀ v, feasible v → loss M d w ≤ loss M d v) : kkt M d w := by
  exact NeighborConditioning.Certificates.loss_min_kkt M d hw hmin

theorem inverse_kkt_exists [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) : ∃ z, kkt M d z := by
  exact NeighborConditioning.Certificates.inverse_kkt_exists M N hNM d

theorem safe_positive [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {w z y : I → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) (i : I)
    (hstrict : 2 * dualGap M d w y * sqNorm (N i) < w i ^ 2) :
    0 < z i ∧ gradient M d z i = 0 := by
  exact NeighborConditioning.Certificates.safe_positive M N hNM d hw hz hy i hstrict

theorem recover_gradient [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d z : I → ℝ) : recover N d (gradient M d z) = z := by
  exact NeighborConditioning.Certificates.recover_gradient M N hNM d z

theorem recover_injective [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {s t : I → ℝ}
    (hd : (s - t) ⬝ᵥ (recover N d s - recover N d t) ≤ 0) : s = t := by
  exact NeighborConditioning.Certificates.recover_injective M N hNM d hd

theorem restricted_unique [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) (Z F : Set I) {s t : I → ℝ}
    (hs : ∀ i, i ∉ Z → s i = 0) (ht : ∀ i, i ∉ Z → t i = 0)
    (hsZ : ∀ i ∈ Z, (i ∈ F → recover N d s i = 0) ∧
      (i ∉ F → 0 ≤ s i ∧ 0 ≤ recover N d s i ∧ s i * recover N d s i = 0))
    (htZ : ∀ i ∈ Z, (i ∈ F → recover N d t i = 0) ∧
      (i ∉ F → 0 ≤ t i ∧ 0 ≤ recover N d t i ∧ t i * recover N d t i = 0)) :
    s = t := by
  exact NeighborConditioning.Certificates.restricted_unique M N hNM d Z F hs ht hsZ htZ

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
  exact NeighborConditioning.Certificates.assemble_blocks N d Z F block part s hcut hout hpart hjoin hvalid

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
  exact NeighborConditioning.Certificates.screened_recovery M N hNM d hw hy Z hpos F hzero s hs hsZ

theorem face_unique [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) (F : Set I) {s t : I → ℝ}
    (hs : ∀ i, i ∉ F → s i = 0) (ht : ∀ i, i ∉ F → t i = 0)
    (hsF : ∀ i ∈ F, recover N d s i = 0) (htF : ∀ i ∈ F, recover N d t i = 0) :
    s = t := by
  exact NeighborConditioning.Certificates.face_unique M N hNM d F hs ht hsF htF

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
  exact NeighborConditioning.Certificates.exact_face_exists M N hNM d hw hy Z hpos C _hCZ hcut

end Certificates

end NeighborConditioningChallenge
