module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace RateStart

noncomputable section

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

def mulVector {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ e : Fin n, K i e * x e

def squaredLoss {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, (mulVector K x i - y i)^2

def isFit {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    ∀ b : Fin n → ℝ, (∀ i, 0 ≤ b i) → squaredLoss K y x ≤ squaredLoss K y b

def gammaMGF (shape invariant x : ℝ) : ℝ :=
  invariant + (1 - invariant) * (1 - x / ((1 - invariant) * shape)) ^ (-shape)

def gammaInverse (shape invariant y : ℝ) : ℝ :=
  (1 - invariant) * shape * (1 - ((y - invariant) / (1 - invariant)) ^ (-(1 / shape)))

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

end

end RateStart
