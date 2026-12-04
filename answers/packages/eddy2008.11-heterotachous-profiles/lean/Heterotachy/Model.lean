import Mathlib

open scoped BigOperators
open Filter MeasureTheory

namespace Heterotachy

abbrev Word (n : ℕ) := Bool → Fin n → Bool

def bitMass (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

noncomputable def blockMass {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, bitMass p (x i)

noncomputable def splitMass {n : ℕ} (s f : ℝ) (x : Word n) : ℝ :=
  blockMass s (x false) * blockMass f (x true)

noncomputable def mixture {n : ℕ} (s f : ℝ) (x : Word n) : ℝ :=
  (splitMass s f x + splitMass f s x) / 2

noncomputable def pooled {n : ℕ} (s f : ℝ) (x : Word n) : ℝ :=
  splitMass ((s + f) / 2) ((s + f) / 2) x

noncomputable def null {n : ℕ} (q : ℝ) (x : Word n) : ℝ := splitMass q q x

noncomputable def kl (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

noncomputable def threshold (full : Bool) (q s f : ℝ) : ℝ :=
  if full then (kl s q + kl f q) / 2 else kl ((s + f) / 2) q

noncomputable def score {n : ℕ} (full : Bool) (q s f : ℝ) (x : Word n) : ℝ :=
  Real.log ((if full then mixture s f x else pooled s f x) / null q x)

noncomputable def slope (p q : ℝ) : ℝ :=
  Real.log (p * (1 - q) / (q * (1 - p)))

noncomputable def sd (full : Bool) (q s f : ℝ) : ℝ :=
  if full then Real.sqrt ((s * (1 - s) * (slope s q)^2 +
    f * (1 - f) * (slope f q)^2) / 2)
  else Real.sqrt ((s * (1 - s) + f * (1 - f)) / 2) * slope ((s + f) / 2) q

abbrev Database (n m : ℕ) := Fin (m + 1) → Word n
abbrev Rule (n m : ℕ) := Database n m → Fin (m + 1) → ℝ

def IsRule {n m : ℕ} (r : Rule n m) : Prop :=
  (∀ x i, 0 ≤ r x i) ∧ ∀ x, (∑ i, r x i) = 1

def RanksBy {n m : ℕ} (r : Rule n m) (s : Word n → ℝ) : Prop :=
  ∀ x i, 0 < r x i → ∀ j, s (x j) ≤ s (x i)

def total {n : ℕ} (x : Word n) : ℕ :=
  ∑ b : Bool, ∑ i : Fin n, if x b i then 1 else 0

def UsesTotals {n m : ℕ} (r : Rule n m) : Prop :=
  ∀ x y, (∀ i, total (x i) = total (y i)) → ∀ i, r x i = r y i

noncomputable def success {n m : ℕ} (q s f : ℝ) (r : Rule n m) : ℝ :=
  (∑ i, ∑ x : Database n m, r x i *
    (∏ j, if i = j then mixture s f (x j) else null q (x j))) / (m + 1 : ℝ)

def Valid (q s f : ℝ) : Prop := 0 < q ∧ q < f ∧ f < s ∧ s < 1

noncomputable def logSize (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (m n : ℝ) / (2 * (n : ℝ))

noncomputable def centeredLogSize (m : ℕ → ℕ) (q s f : ℝ) (full : Bool) (n : ℕ) : ℝ :=
  (Real.log (m n : ℝ) - (2 * (n : ℝ)) * threshold full q s f) / Real.sqrt (2 * (n : ℝ))

noncomputable def normalCDF (x : ℝ) : ℝ :=
  (∫ t in Set.Iic x, Real.exp (-(t^2) / 2)) / Real.sqrt (2 * Real.pi)

noncomputable def matchAt (μ t : ℝ) : ℝ := (1 + Real.exp (-2 * μ * t)) / 2

noncomputable def forecast (p ratio : ℝ) : ℝ := (1 + (2 * p - 1) ^ ratio) / 2

end Heterotachy
