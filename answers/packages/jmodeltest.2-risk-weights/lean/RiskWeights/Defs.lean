import Mathlib

open scoped BigOperators

noncomputable section

namespace RiskWeights

abbrev Weights (n : ℕ) := Fin n → ℝ
abbrev Loss (n : ℕ) := Fin n → Fin n → ℝ
abbrev Branch (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Simplex {n : ℕ} (p : Weights n) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def PositiveRef {n : ℕ} (p : Weights n) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

def euclideanLoss {n d : ℕ} (b : Fin n → Branch d) : Loss n :=
  fun i j => dist (b i) (b j)

def lineLoss {n : ℕ} (b : Weights n) : Loss n :=
  fun i j => |b i - b j|

def risk {n : ℕ} (D : Loss n) (p : Weights n) : Weights n :=
  fun i => ∑ j, D i j * p j

def inner {n : ℕ} (x y : Weights n) : ℝ :=
  ∑ i, x i * y i

def norm2 {n : ℕ} (x : Weights n) : ℝ :=
  Real.sqrt (inner x x)

def center {n : ℕ} (x : Weights n) : Weights n :=
  fun i => x i - (∑ j, x j) / (n : ℝ)

def aggregate {m n : ℕ} (group : Fin m → Fin n) (p : Weights m) : Weights n :=
  fun a => ∑ i, if group i = a then p i else 0

def groupedLoss {m n : ℕ} (group : Fin m → Fin n) (D : Loss n) : Loss m :=
  fun i j => D (group i) (group j)

def summary {n : ℕ} (f p : Weights n) : ℝ :=
  ∑ i, p i * f i

def groupValues {m n : ℕ} (group : Fin m → Fin n) (f : Weights m) (a : Fin n) :
    Set ℝ :=
  {z | ∃ i, group i = a ∧ f i = z}

def regret {n : ℕ} (g p : Weights n) : ℝ :=
  ∑ i, p i * g i

def kl {n : ℕ} (q π : Weights n) : ℝ :=
  ∑ i, if q i = 0 then 0 else q i * Real.log (q i / π i)

def gibbs {n : ℕ} (π g : Weights n) (β : ℝ) : Weights n :=
  fun i => (π i * Real.exp (-β * g i)) /
    (∑ j, π j * Real.exp (-β * g j))

def restricted {n : ℕ} (π g : Weights n) : Weights n :=
  fun i => if g i = 0 then π i / (∑ j, if g j = 0 then π j else 0) else 0

def RegretOptimum {n : ℕ} (π g : Weights n) (ρ : ℝ) (q : Weights n) : Prop :=
  Simplex q ∧ regret g q ≤ ρ * regret g π ∧
    ∀ v, Simplex v → regret g v ≤ ρ * regret g π → kl q π ≤ kl v π

end RiskWeights
