import Mathlib

noncomputable section

/-!
Finite matrix algebra for the spectral calibration.
Source-reviewed draft; deliberately not compiled in this task.

The paper constructs the flag projectors in a finite-dimensional space.
This module proves their required algebra from the explicit orthonormality
identities. It does not postulate a tree-space distance or shortestness.
-/

open scoped BigOperators

namespace ApartmentGeodesics

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

def outer {d : ℕ} (u : Fin d → ℝ) : Mat d := fun i j => u i * u j

def frob {d : ℕ} (A B : Mat d) : ℝ := ∑ i, ∑ j, A i j * B i j

def featureSum {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d) : Mat d :=
  ∑ i, a i • P i

def flatten {d : ℕ} (A : Mat d) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

theorem frob_comm {d : ℕ} (A B : Mat d) : frob A B = frob B A := by
  simp only [frob]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem frob_add_left {d : ℕ} (A B C : Mat d) :
    frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]

theorem frob_smul_left {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob (a • A) B = a * frob A B := by
  simp [frob, Finset.mul_sum, mul_assoc]

theorem frob_smul_right {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob A (a • B) = a * frob A B := by
  rw [frob_comm, frob_smul_left, frob_comm B A]

theorem frob_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Mat d) (B : Mat d) :
    frob (∑ i ∈ s, A i) B = ∑ i ∈ s, frob (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob]
  | @insert i s hi ih =>
      simp [Finset.sum_insert, hi, frob_add_left, ih]

theorem frob_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : Mat d) (B : ι → Mat d) :
    frob A (∑ i ∈ s, B i) = ∑ i ∈ s, frob A (B i) := by
  rw [frob_comm, frob_sum_left]
  exact Finset.sum_congr rfl (fun i _ => frob_comm (B i) A)

/-- Equation (3): rank-one Frobenius products are squared vector products. -/
theorem frob_outer {d : ℕ} (u v : Fin d → ℝ) :
    frob (outer u) (outer v) = (vecDot u v)^2 := by
  unfold frob outer vecDot
  calc
    (∑ i, ∑ j, (u i * u j) * (v i * v j)) =
        ∑ i, ∑ j, (u i * v i) * (u j * v j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ i, u i * v i) * (∑ j, u j * v j) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]
    _ = (∑ i, u i * v i)^2 := by ring

/-- Orthonormal flag increments give orthonormal rank-one projectors. -/
theorem outer_orthogonal {d k : ℕ} (u : Fin k → Fin d → ℝ)
    (hu : ∀ i j, vecDot (u i) (u j) = if i = j then 1 else 0) :
    ∀ i j, frob (outer (u i)) (outer (u j)) = if i = j then 1 else 0 := by
  intro i j
  rw [frob_outer, hu]
  split_ifs <;> norm_num

/-- The exact within-chamber squared-length calculation. -/
theorem feature_sq {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P) (featureSum a P) = ∑ i, (a i)^2 := by
  classical
  unfold featureSum
  rw [frob_sum_left]
  simp_rw [frob_smul_left, frob_sum_right, frob_smul_right, hP]
  simp [pow_two]

theorem feature_sub {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d) :
    featureSum a P - featureSum b P = featureSum (fun i => a i - b i) P := by
  unfold featureSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact (sub_smul (a i) (b i) (P i)).symm

theorem feature_distance_sq {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P - featureSum b P)
      (featureSum a P - featureSum b P) = ∑ i, (a i - b i)^2 := by
  rw [feature_sub]
  exact feature_sq _ _ hP

/-- Equal-time blocks depend only on their endpoint projectors. -/
theorem tied_block_telescopes {d : ℕ} (P : ℕ → Mat d) (t : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) = t • (P n - P 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [smul_sub]
      abel

theorem tied_block_refinement_invariant {d : ℕ} (P Q : ℕ → Mat d)
    (t : ℝ) (n m : ℕ) (h0 : P 0 = Q 0) (h1 : P n = Q m) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) =
      ∑ j ∈ Finset.range m, t • (Q (j+1) - Q j) := by
  rw [tied_block_telescopes, tied_block_telescopes, h0, h1]

theorem frob_self_nonneg {d : ℕ} (A : Mat d) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem flatten_norm_sq {d : ℕ} (A : Mat d) : ‖flatten A‖^2 = frob A A := by
  simp [flatten, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, frob,
    Real.norm_eq_abs, sq_abs, pow_two]

/-- Removing off-diagonal entries contracts the squared Frobenius norm. -/
theorem diagonal_contraction_sq {d : ℕ} (A : Mat d) :
    (∑ i, (A i i)^2) ≤ frob A A := by
  unfold frob
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : Fin d => (A i j)^2)
    (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  simpa only [pow_two] using h

theorem frob_diagonal {d : ℕ} (a b : Fin d → ℝ) :
    frob (Matrix.diagonal a) (Matrix.diagonal b) = ∑ i, a i * b i := by
  classical
  simp [frob, Matrix.diagonal_apply]

/-- Spectral coefficients in [0,H] give legal diagonal retraction coordinates. -/
theorem spectral_diagonal_bounds {d k : ℕ} (a : Fin k → ℝ)
    (u : Fin k → Fin d → ℝ) (H : ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ H)
    (hrow : ∀ i, (∑ j, (u j i)^2) = 1) :
    ∀ i, 0 ≤ featureSum a (fun j => outer (u j)) i i ∧
      featureSum a (fun j => outer (u j)) i i ≤ H := by
  intro i
  have hid : featureSum a (fun j => outer (u j)) i i =
      ∑ j, a j * (u j i)^2 := by
    simp [featureSum, outer, pow_two, mul_assoc]
  rw [hid]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j).1 (sq_nonneg _)
  · calc
      (∑ j, a j * (u j i)^2) ≤ ∑ j, H * (u j i)^2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha j).2 (sq_nonneg _)
      _ = H * ∑ j, (u j i)^2 := by rw [Finset.mul_sum]
      _ = H := by rw [hrow]; ring

end ApartmentGeodesics

end
