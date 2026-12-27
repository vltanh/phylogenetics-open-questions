import Mathlib

open scoped BigOperators

namespace LocalFragment

noncomputable section

def positiveGeom (r s : ℝ) : ℝ := (1 - r) * s / (1 - r * s)

def compounded (b z : ℝ) : ℝ := (1 - b) * z / (1 - b * z)

def continuation (r b : ℝ) : ℝ := r + (1 - r) * b

def fragmentWeight (r : ℝ) (length : ℕ) : ℝ := (1 - r) * r ^ (length - 1)

def expandMove {X C : Type*} [DecidableEq X] [DecidableEq C]
    (r : ℝ) (next : X → X → ℝ) (prior : C → ℝ) (source destination : X × C) : ℝ :=
  (if source = destination then r else 0) +
    (1 - r) * next source.1 destination.1 * prior destination.2

def untypedBlock {A C : Type*} [Fintype C]
    (rho : ℝ) (prior : C → ℝ) (emit : C → A → ℝ) (columns : List A) : ℝ :=
  fragmentWeight rho columns.length * ∑ c, prior c * (columns.map (emit c)).prod

def expandedRun (opening closing rho self : ℝ) (extra : ℕ) : ℝ :=
  opening * closing *
    (∑ k ∈ Finset.range (extra + 1), ((Nat.choose extra k : ℕ) : ℝ) *
      self ^ k * (1 - rho) ^ (k + 1) * rho ^ (extra - k))

def mixMean {C : Type*} [Fintype C] (prior h : C → ℝ) : ℝ :=
  ∑ c, prior c * h c

def mixCovariance {C : Type*} [Fintype C] (prior h : C → ℝ) : ℝ :=
  (∑ c, prior c * h c ^ 2) - (mixMean prior h) ^ 2

end

end LocalFragment
