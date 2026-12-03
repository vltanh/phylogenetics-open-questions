import MarkovRegimes.Challenge

namespace MarkovRegimesSolution

open MarkovRegimes
open scoped BigOperators

theorem block_factorization {r d m : ℕ} (P : Model r d m) (valid : P.Stochastic)
    (k : ℕ) (h : Word d m) (y : Fin d) :
    firstBlock P h k = leftFactor P h k * rightFactor P h k ∧
    extendedBlock P h y k =
      leftFactor P h k * edge P h y * rightFactor P (advance h y) k ∧
    (∀ i, ∑ v, rightFactor P h k i v = 1) := by
  sorry

theorem block_gauges {r d m : ℕ} (P Q : Model r d m)
    (validP : P.Stochastic) (validQ : Q.Stochastic)
    (k : ℕ) (ranks : FullBlocks P k) (data : SameData P Q (m + 2 * k + 1)) :
    ∃ S : Word d m → Square r,
      (∀ h, (S h).det ≠ 0 ∧ (∀ i, ∑ j, S h i j = 1) ∧
        leftFactor Q h k = leftFactor P h k * S h ∧
        rightFactor Q h k = (S h)⁻¹ * rightFactor P h k) ∧
      ∀ h y, edge Q h y = (S h)⁻¹ * edge P h y * S (advance h y) := by
  sorry

theorem observable_kruskal_slices {r d m : ℕ} (P : Model r d m)
    (valid : P.Stochastic) (positive : P.Positive) (invertible : P.transition.det ≠ 0)
    (k : ℕ) (v : Word d m) (R : Rectangle v) (I J : Word d m → Fin r → Word d k)
    (minors : ∀ h, ((firstBlock P h k).submatrix (I h) (J h)).det ≠ 0)
    (separating : Function.Injective (ratio P R)) :
    rectangleProduct P R = Matrix.diagonal (ratio P R) ∧
    observableSlice P k I J R =
      leftFactor P v k * Matrix.diagonal (ratio P R) * rightFactor P v k ∧
    ∀ i j : Fin r, i ≠ j →
      (ratio P R j) - (ratio P R i) ≠ 0 := by
  sorry

theorem normalized_slice_uniqueness {r d k : ℕ}
    (L L' : Matrix (Word d k) (Fin r) ℝ) (C C' : Matrix (Fin r) (Word d k) ℝ)
    (delta delta' : Fin r → ℝ) (full : (L * C).rank = r)
    (separating : Function.Injective delta)
    (normalized : ∀ i, (∑ v, C i v) = 1 ∧ (∑ v, C' i v) = 1)
    (slice0 : L * C = L' * C')
    (slice1 : L * Matrix.diagonal delta * C = L' * Matrix.diagonal delta' * C') :
    ∃ σ : Equiv.Perm (Fin r),
      (∀ u i, L' u i = L u (σ i)) ∧ (∀ i v, C' i v = C (σ i) v) ∧
      ∀ i, delta' i = delta (σ i) := by
  sorry

theorem exact_identifiability {r d m : ℕ} (hr : 0 < r) (hd : 2 ≤ d) (hm : 0 < m)
    (P Q : Model r d m) (validP : P.Stochastic) (positive : P.Positive)
    (validQ : Q.Stochastic) (k : ℕ) (good : Good P k)
    (data : SameData P Q (m + 2 * k + 1)) :
    Relabeled P Q := by
  sorry

theorem source_initial_identifiability {r d m : ℕ}
    (hr : 0 < r) (hd : 2 ≤ d) (hm : 0 < m) (P Q : Model r d m)
    (validP : P.Stochastic) (positive : P.Positive) (validQ : Q.Stochastic)
    (k : ℕ) (good : Good (startFromFirst P) k)
    (data : SameData (startFromFirst P) (startFromFirst Q) (m + 2 * k + 1)) :
    Relabeled P Q := by
  sorry

theorem generic_conditions {r d m : ℕ} (hr : 0 < r) (hd : 2 ≤ d) (hm : 0 < m)
    (k : ℕ) (capacity : r ≤ (k + d - 1).choose (d - 1)) :
    (Generic (parameters (r := r) (d := d) (m := m))
      (fun P => P.Stochastic ∧ P.Positive) (fun P => Good P k)) ∧
    (Generic (parameters (r := r) (d := d) (m := m))
      (fun P => P.Stochastic ∧ P.Positive) (fun P => Good (startFromFirst P) k)) ∧
    (Generic (dynamics (r := r) (d := d) (m := m))
      (fun P => P.Stochastic ∧ P.Positive ∧ Stationary P) (fun P => Good P k)) := by
  sorry

theorem minimality {r s d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    (P : Model r d m) (Q : Model s d m)
    (validP : P.Stochastic) (positive : P.Positive) (validQ : Q.Stochastic)
    (k : ℕ) (good : Good P k) (data : SameData P Q (m + 2 * k + 1)) :
    r ≤ s ∧ (2 ≤ r → s ≤ r → ¬ IgnoresOldest Q) := by
  sorry

theorem nongeneric_obstructions (m : ℕ) (hm : 0 < m) :
    (∃ P Q : Model 2 2 m, P.Stochastic ∧ Q.Stochastic ∧ P.Positive ∧ Q.Positive ∧
      P.transition.det ≠ 0 ∧ Q.transition.det ≠ 0 ∧
      AllLengths P Q ∧ ¬ Relabeled P Q) ∧
    (∃ P Q : Model 2 2 m, P.Stochastic ∧ Q.Stochastic ∧ P.Positive ∧ Q.Positive ∧
      P.transition.det = 0 ∧ Q.transition.det = 0 ∧
      (∀ h, P.emission h 1 0 ≠ P.emission h 1 1 ∧ Q.emission h 1 0 ≠ Q.emission h 1 1) ∧
      AllLengths P Q ∧ ¬ Relabeled P Q) := by
  sorry

end MarkovRegimesSolution
