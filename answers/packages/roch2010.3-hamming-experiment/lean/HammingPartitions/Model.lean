import Mathlib

open scoped BigOperators

namespace HammingPartitions

noncomputable section

open Classical

abbrev Alignment (n k r : ℕ) := Fin n → Fin k → Fin r
abbrev Counts (n : ℕ) := Fin n → Fin n → ℕ
abbrev Coefficient (k r : ℕ) := Fin k → Fin r → ℝ

def centered (v : Coefficient k r) : Prop := ∀ t, ∑ a, v t a = 0

def centeredIndicator (t : Fin k) (a : Fin r) : Coefficient k r :=
  fun u b => if u = t then (if b = a then 1 else 0) - (1 : ℝ) / r else 0

def mapCoefficients (x : Alignment n k r) (v : Coefficient k r) (i : Fin n) : ℝ :=
  ∑ t, v t (x i t)

def prefixRank (x : Alignment n k r) (h : ℕ) : Prop :=
  ∀ v, centered v → (∀ i : Fin n, i.val < h → mapCoefficients x v i = 0) → v = 0

def twoPointRigid (x : Alignment n k r) : Prop :=
  ∀ v, centered v →
    (∀ i, mapCoefficients x v i ∈ ({-(1 : ℝ) / r, 1 - (1 : ℝ) / r} : Set ℝ)) →
    ∃ t a, v = centeredIndicator t a

def good (x : Alignment n k r) : Prop := prefixRank x (n / 2) ∧ twoPointRigid x

def productMass (p : Fin n → Fin k → Fin r → ℝ) (x : Alignment n k r) : ℝ :=
  ∏ i, ∏ t, p i t (x i t)

def emissionTable (p : Fin n → Fin k → Fin r → ℝ) (δ : ℝ) : Prop :=
  (∀ i t a, δ ≤ p i t a) ∧ (∀ i t, ∑ a, p i t a = 1)

def failureMass (p : Fin n → Fin k → Fin r → ℝ) : ℝ := by
  classical
  exact ∑ x : Alignment n k r, if good x then 0 else productMass p x

def errorBound (n k r : ℕ) (δ : ℝ) : ℝ :=
  let h := n / 2
  let d := k * (r - 1)
  Real.exp (-(h : ℝ) * δ / 8) + (2 : ℝ) ^ d * Real.exp (-((n - h : ℕ) : ℝ) * δ ^ 2)

def hamming (x : Alignment n k r) : Counts n :=
  fun i j => (Finset.univ.filter fun t => x i t ≠ x j t).card

def sameOrbit (x y : Alignment n k r) : Prop :=
  ∃ sites : Fin k ≃ Fin k, ∃ relabel : Fin k → (Fin r ≃ Fin r),
    ∀ i t, y i t = relabel t (x i (sites t))

def decodingError (p : Fin n → Fin k → Fin r → ℝ)
    (decode : Counts n → Alignment n k r) : ℝ := by
  classical
  exact ∑ x, if sameOrbit x (decode (hamming x)) then 0 else productMass p x

def orbitFailure (p : Alignment n k r → ℝ)
    (decode : Counts n → Alignment n k r) : ℝ := by
  classical
  exact ∑ x, if sameOrbit x (decode (hamming x)) then 0 else p x

def orbitInvariant (p : Alignment n k r → ℝ) : Prop :=
  ∀ x y, sameOrbit x y → p x = p y

end

end HammingPartitions
