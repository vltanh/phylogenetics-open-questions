import Mathlib

/-!
Finite probability certificates and the deterministic quantities of the paper.
The probability model is explicit: weights on a finite type, with nonnegative
weights summing to one. These definitions do not assume any desired error bound.
-/

noncomputable section

namespace CriticalHeight

def Law (Ω : Type*) [Fintype Ω] :=
  {weight : Ω → ℝ // (∀ ω, 0 ≤ weight ω) ∧ (∑ ω, weight ω) = 1}

namespace Law

variable {Ω : Type*} [Fintype Ω]

def weight (p : Law Ω) : Ω → ℝ := p.1

theorem nonneg (p : Law Ω) (ω : Ω) : 0 ≤ p.weight ω := p.2.1 ω

theorem total (p : Law Ω) : (∑ ω, p.weight ω) = 1 := p.2.2

end Law

variable {Ω : Type*} [Fintype Ω]

def mean (p : Law Ω) (X : Ω → ℝ) : ℝ := ∑ ω, p.weight ω * X ω

def mass (p : Law Ω) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if A ω then p.weight ω else 0

def moment2 (p : Law Ω) (X : Ω → ℝ) (m : ℝ) : ℝ :=
  mean p (fun ω => (X ω - m) ^ 2)

def variance (p : Law Ω) (X : Ω → ℝ) : ℝ := moment2 p X (mean p X)

def mixtureMass {Η Ξ : Type*} [Fintype Η] [Fintype Ξ]
    (p : Law Η) (q : Η → Law Ξ) (A : Η → Ξ → Prop) : ℝ :=
  mean p (fun h => mass (q h) (A h))

def clipUnit (x : ℝ) : ℝ := min 1 (max 0 x)

def finiteRisk (n B L D H R C s : ℝ) : ℝ :=
  3 * n * D / (B * L) +
  512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 +
  n ^ 2 * B * L / R ^ 2 + C * n ^ 2 / (B * s ^ 2)

def bias (L H R : ℝ) : ℝ := (2 * H + R) / L

def prefixMean (j A ι : ℝ) : ℝ := j + ι * A

def prefixVariance (j A ι : ℝ) : ℝ := 2 * j * A + ι * (A ^ 2 + A)

def criticalGenerator (ι : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (z + ι) * (f (z + 1) - f z) + z * (f (z - 1) - f z)

def correlation (B L : ℝ) {J : Type*} [Fintype J]
    (left right : J → ℝ) : ℝ := (∑ i, left i * right i) / (B * L)

def innerSites {α : Type*} [DecidableEq α] (S : Finset α)
    (position : α → ℝ) (s e H : ℝ) : Finset α := by
  classical
  exact S.filter fun x => s + H < position x ∧ position x ≤ e - H

def outerSites {α : Type*} [DecidableEq α] (S : Finset α)
    (position : α → ℝ) (s e H : ℝ) : Finset α := by
  classical
  exact S.filter fun x => s - H < position x ∧ position x ≤ e + H

def jointBlock {α : Type*} [DecidableEq α] (S : Finset α)
    (left right : α → ℝ) (s e : ℝ) : Finset α := by
  classical
  exact S.filter fun x => s < left x ∧ left x ≤ e ∧ s < right x ∧ right x ≤ e

end CriticalHeight
