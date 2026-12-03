import Mathlib

open scoped BigOperators

namespace PottsVariational

noncomputable section

abbrev Posterior (q : ℕ) := Fin q → ℝ

structure Trial (q n : ℕ) where
  probability : Fin n → ℝ
  posterior : Fin n → Posterior q

def consistent (T : Trial q n) : Prop :=
  (∀ i, 0 ≤ T.probability i) ∧ (∑ i, T.probability i = 1) ∧
  (∀ i a, 0 ≤ T.posterior i a) ∧ (∀ i, ∑ a, T.posterior i a = 1) ∧
  (∀ a, ∑ i, T.probability i * T.posterior i a = (1 : ℝ) / q)

def positiveAtoms (T : Trial q n) : Prop := ∀ i a, 0 < T.posterior i a

def atomMass (T : Trial q n) (η : Posterior q) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => T.posterior i = η), T.probability i

def colorInvariant (T : Trial q n) : Prop :=
  ∀ (perm : Fin q ≃ Fin q) (η : Posterior q),
    atomMass T (fun a => η (perm a)) = atomMass T η

def centered (η : Posterior q) (a : Fin q) : ℝ := (q : ℝ) * η a - 1

def centeredEntropy (x : ℝ) : ℝ := (1 + x) * Real.log (1 + x) - x

def edgeOverlap (λ : ℝ) (η ν : Posterior q) : ℝ :=
  1 + λ / q * ∑ a, centered η a * centered ν a

def starOverlap (λ : ℝ) (η : Fin d → Posterior q) : ℝ :=
  (∑ a, ∏ j, 1 + λ * centered (η j) a) / q

def complexity (T : Trial q n) (k : ℕ) (λ : ℝ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) / 2 *
    (∑ i, ∑ j, T.probability i * T.probability j *
      centeredEntropy (edgeOverlap λ (T.posterior i) (T.posterior j) - 1)) -
    ∑ sample : Fin (k + 1) → Fin n,
      (∏ j, T.probability (sample j)) *
        centeredEntropy (starOverlap λ (fun j => T.posterior (sample j)) - 1)

def scale (T : Trial q n) (s : ℝ) : Trial q n where
  probability := T.probability
  posterior := fun i a => (1 - s) / q + s * T.posterior i a

def rareTrial (color : Fin q) (p t : ℝ) : Trial q 2 where
  probability := fun i => if i = 0 then p else 1 - p
  posterior := fun i a =>
    let multiplier := if i = 0 then 1 else -p / (1 - p)
    let direction := if a = color then (q : ℝ) - 1 else -1
    (1 + t * multiplier * direction) / q

def diluteCoefficient (q k : ℕ) (λ t : ℝ) : ℝ :=
  let c := ((q : ℝ) - 1) * t ^ 2
  ((k + 1 : ℕ) : ℝ) / 2 *
    (centeredEntropy (λ * c) - k * centeredEntropy (λ ^ 2 * c))

def ksEigenvalue (k : ℕ) : ℝ := 1 / Real.sqrt k

def entropyCurve (q : ℕ) (x : ℝ) : ℝ :=
  x * Real.log ((q : ℝ) * x) +
    (1 - x) * Real.log ((q : ℝ) * (1 - x) / ((q : ℝ) - 1))

def entropyContracts (q k : ℕ) (λ : ℝ) : Prop :=
  ∃ r : ℝ, (k : ℝ) * r < 1 ∧
    ∀ x ∈ Set.Ioc ((1 : ℝ) / q) 1,
      entropyCurve q ((1 - λ) / q + λ * x) ≤ r * entropyCurve q x

def curvatureDiscriminant (q k : ℕ) (λ : ℝ) : ℝ :=
  let a : ℝ := (1 - λ) / q
  (1 - 2 * a - k * λ) ^ 2 - 4 * ((k : ℝ) - 1) * a * (1 - a)

end

end PottsVariational
