import Mathlib

open scoped BigOperators

namespace RateStartChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def frobeniusSq {n : ℕ} (A : Square n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

def innerTrace {n : ℕ} (H A : Square n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, H i j * A i j

structure Spectrum (n : ℕ) where
  basis : Square n
  eigenvalue : Fin n → ℝ
  columns : basis.transpose * basis = 1
  rows : basis * basis.transpose = 1

def applyToSpectrum {n : ℕ} (S : Spectrum n) (f : ℝ → ℝ) : Square n :=
  S.basis * Matrix.diagonal (fun i => f (S.eigenvalue i)) * S.basis.transpose

def clip (a y : ℝ) : ℝ := min 1 (max a y)

theorem frobenius_spectral_lipschitz {n : ℕ} (A B : Spectrum n) (a L : ℝ)
    (hL : 0 ≤ L) (g : ℝ → ℝ)
    (ha : ∀ i, A.eigenvalue i ∈ Set.Icc a 1) (hb : ∀ i, B.eigenvalue i ∈ Set.Icc a 1)
    (lip : ∀ x ∈ Set.Icc a 1, ∀ y ∈ Set.Icc a 1, |g x - g y| ≤ L * |x - y|) :
    frobeniusSq (applyToSpectrum A g - applyToSpectrum B g) ≤
      L^2 * frobeniusSq (applyToSpectrum A id - applyToSpectrum B id) := by
  sorry

theorem clipping_contracts_to_feasible {n : ℕ} (empirical population : Spectrum n)
    (a : ℝ) (h : ∀ i, population.eigenvalue i ∈ Set.Icc a 1) :
    frobeniusSq (applyToSpectrum empirical (clip a) - applyToSpectrum population id) ≤
      frobeniusSq (applyToSpectrum empirical id - applyToSpectrum population id) := by
  sorry

theorem spectral_margin {n : ℕ} (empirical population : Spectrum n)
    (a η : ℝ) (hη : 0 ≤ η)
    (herr : frobeniusSq (applyToSpectrum empirical id - applyToSpectrum population id) ≤ η^2)
    (hobs : ∀ i, a + η ≤ empirical.eigenvalue i) (htop : ∀ i, population.eigenvalue i ≤ 1) :
    ∀ i, population.eigenvalue i ∈ Set.Icc a 1 := by
  sorry

theorem corrected_distance_bound {n : ℕ} (empirical population : Spectrum n)
    (H : Square n) (a L η : ℝ) (hL : 0 ≤ L) (hη : 0 ≤ η) (g : ℝ → ℝ)
    (hpop : ∀ i, population.eigenvalue i ∈ Set.Icc a 1)
    (herr : frobeniusSq (applyToSpectrum empirical id - applyToSpectrum population id) ≤ η^2)
    (lip : ∀ x ∈ Set.Icc a 1, ∀ y ∈ Set.Icc a 1, |g x - g y| ≤ L * |x - y|) :
    |innerTrace H (applyToSpectrum empirical (fun z => g (clip a z))) -
      innerTrace H (applyToSpectrum population g)| ≤ Real.sqrt (frobeniusSq H) * L * η := by
  sorry

def mulVector {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ e : Fin n, K i e * x e

def squaredLoss {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, (mulVector K x i - y i)^2

def isFit {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    ∀ b : Fin n → ℝ, (∀ i, 0 ≤ b i) → squaredLoss K y x ≤ squaredLoss K y b

theorem image_projection_bound {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (estimate truth : Fin n → ℝ)
    (hfit : isFit K y estimate) (hnonnegative : ∀ i, 0 ≤ truth i) :
    squaredLoss K (mulVector K truth) estimate ≤ squaredLoss K y truth := by
  sorry

theorem branch_coordinate_bound {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin m) ℝ) (hR : R * K = 1)
    (y bounds : Fin m → ℝ) (estimate truth : Fin n → ℝ)
    (hfit : isFit K y estimate) (hnonnegative : ∀ i, 0 ≤ truth i)
    (herr : ∀ i, |y i - mulVector K truth i| ≤ bounds i) (edge : Fin n) :
    |estimate edge - truth edge| ≤
      Real.sqrt (∑ i : Fin m, (R edge i)^2) * Real.sqrt (∑ i : Fin m, (bounds i)^2) := by
  sorry

theorem linear_inverse_row_bound {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin m) ℝ) (hR : R * K = 1)
    (y bounds : Fin m → ℝ) (estimate truth : Fin n → ℝ)
    (hs : estimate = mulVector R y)
    (herr : ∀ i, |y i - mulVector K truth i| ≤ bounds i) (edge : Fin n) :
    |estimate edge - truth edge| ≤ ∑ i : Fin m, |R edge i| * bounds i := by
  sorry

def gammaMGF (shape invariant x : ℝ) : ℝ :=
  invariant + (1 - invariant) * (1 - x / ((1 - invariant) * shape)) ^ (-shape)

def gammaInverse (shape invariant y : ℝ) : ℝ :=
  (1 - invariant) * shape * (1 - ((y - invariant) / (1 - invariant)) ^ (-(1 / shape)))

theorem gamma_all_sites_inverse (shape invariant x : ℝ) (hshape : 0 < shape)
    (hinv : 0 ≤ invariant ∧ invariant < 1) (hx : x ≤ 0) :
    gammaInverse shape invariant (gammaMGF shape invariant x) = x := by
  sorry

def siteParsimony (a b c : Fin 4) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 4 =>
    (if s = a then 0 else 1) + (if s = b then 0 else 1) + (if s = c then 0 else 1))

def imputedDifference {R : Type} [Fintype R]
    (weight : R → ℝ) (tipProb : R → Fin 4 → ℝ) : ℝ :=
  (∑ r : R, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
    weight r * tipProb r a * tipProb r b * tipProb r c * siteParsimony a b c) / 3

def trueDifference {R : Type} [Fintype R]
    (weight : R → ℝ) (tipProb : R → Fin 4 → ℝ) : ℝ :=
  ∑ r : R, weight r * (1 - tipProb r 0)

theorem symmetric_star_parsimony_bias {R : Type} [Fintype R]
    (weight : R → ℝ) (tipProb : R → Fin 4 → ℝ)
    (hw : ∀ r, 0 ≤ weight r) (sumW : ∑ r : R, weight r = 1)
    (hp : ∀ r i, 0 ≤ tipProb r i) (sumP : ∀ r, ∑ i : Fin 4, tipProb r i = 1)
    (strict : ∃ (r : R) (j : Fin 4), weight r > 0 ∧ j ≠ 0 ∧ tipProb r j > 0) :
    imputedDifference weight tipProb < trueDifference weight tipProb := by
  sorry

end

end RateStartChallenge
