module

public import StarMoments.StarDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

abbrev Site (n : ℕ) := Fin n → Bool
abbrev Table (n : ℕ) := Site n → ℝ

variable {n : ℕ}

def channel (θ : Fin n → ℝ) (b : Bool) (z : Site n) :=
  ∏ i, (1 + realSign b * θ i * realSign (z i)) / 2

def starTable (θ : Fin n → ℝ) (z : Site n) :=
  (channel θ false z + channel θ true z) / 2

def parameter (θ : Fin n → ℝ) := ∀ i, 0 ≤ θ i ∧ θ i ≤ 1

def closedCFN (p : Table n) : Prop :=
  ∃ r : ℕ, ∃ w : Fin r → ℝ, ∃ θ : Fin r → Fin n → ℝ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, parameter (θ i)) ∧
      ∀ z, p z = ∑ i, w i * starTable (θ i) z

def bernoulli (θ : Fin n → ℝ) (S : Subsets n) :=
  (∏ i ∈ S, θ i) * ∏ i ∈ Finset.univ \ S, (1 - θ i)

def endpoint (S : Subsets n) (i : Fin n) : ℝ := if i ∈ S then 1 else 0

def law (p : Table n) : Prop := (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1

end StarMoments
