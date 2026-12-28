module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace TopologyRecovery

abbrev Clade (L : Type*) := Finset L

def vertexUnion {L : Type*} [DecidableEq L] {k : ℕ}
    (children : Fin k → Clade L) (localClade : Finset (Fin k)) : Clade L :=
  localClade.biUnion children

noncomputable def tripodScore (length : Fin 3 → ℝ) (page : Fin 3) : ℝ :=
  2 * length page - ∑ k, length k

noncomputable def coneScore (radius distance : ℝ) : ℝ :=
  (1 + radius^2 - distance^2) / 2

def everAfter {Ω : Type*} (event : Ω → ℕ → Prop) (start : ℕ) : Set Ω :=
  {sample | ∃ n ≥ start, event sample n}

noncomputable def binomialMass (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p^k * (1-p)^(n-k)

noncomputable def oneFactorError (n : ℕ) (p : ℝ) : ℝ :=
  (∑ k ∈ Finset.range ((n+1)/2), binomialMass n k p) +
    if n % 2 = 0 then binomialMass n (n/2) p / 2 else 0

noncomputable def productRisk (n factors : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - oneFactorError n p)^factors

end TopologyRecovery
