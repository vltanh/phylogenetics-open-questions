import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace AugistLikelihoodChallenge

noncomputable section

def multiply {C : Type*} (a b : C → ℝ) : C → ℝ :=
  fun c => a c * b c

def scorePeak {C : Type*} (row : C → ℝ) : ℝ :=
  sSup (Set.range row)

def normalize {C : Type*} (row : C → ℝ) : C → ℝ :=
  fun c => row c / scorePeak row

def likelihoodAtoms {C G : Type*} [Fintype G] (row : G → C → ℝ) :
    Finset (C → ℝ) := by
  classical
  exact Finset.univ.image fun g => normalize (row g)

def fiberWeight {C G : Type*} [Fintype G] (p : G → ℝ)
    (row : G → C → ℝ) (v : C → ℝ) : ℝ := by
  classical
  exact ∑ g, if normalize (row g) = v then p g else 0

def productDraw {C G H : Type*} [Fintype G] [Fintype H]
    (p : G → ℝ) (q : H → ℝ) (row : G → C → ℝ) (next : H → C → ℝ)
    (v : C → ℝ) : ℝ := by
  classical
  exact ∑ g, ∑ h, if normalize (multiply (row g) (next h)) = v then p g * q h else 0

def groupedDraw {C G H : Type*} [Fintype G] [Fintype H]
    (p : G → ℝ) (q : H → ℝ) (row : G → C → ℝ) (next : H → C → ℝ)
    (v : C → ℝ) : ℝ := by
  classical
  exact ∑ a ∈ likelihoodAtoms row, ∑ b ∈ likelihoodAtoms next,
      if normalize (multiply a b) = v then fiberWeight p row a * fiberWeight q next b else 0

def winningTopologies {C T : Type*} [Fintype C] [DecidableEq T]
    (label : C → T) (row : C → ℝ) : Finset T := by
  classical
  exact (Finset.univ.filter fun c => row c = scorePeak row).image label

def tieWeight {C T : Type*} [Fintype C] [DecidableEq T]
    (label : C → T) (row : C → ℝ) (topology : T) : ℝ :=
  if topology ∈ winningTopologies label row then
    1 / ((winningTopologies label row).card : ℝ) else 0

def countA (sample : Fin 3 → Bool) : ℕ :=
  (Finset.univ.filter fun i => sample i = true).card

def alignedLaw (sample : Fin 3 → Bool) : ℚ :=
  if countA sample = 3 then 2/5 else if countA sample = 0 then 3/5 else 0

def dispersedLaw (sample : Fin 3 → Bool) : ℚ :=
  if countA sample = 2 then 1/5 else if countA sample = 0 then 2/5 else 0

end


noncomputable section

/-- Theorem 1, factorizing a fixed lineage-count event and the matching paths. -/
theorem branchConfigurationMass {Path : Type*} [Fintype Path]
    (countProbability : ℝ) (pathGivenCount : Path → ℝ) (reaches : Path → Prop) [DecidablePred reaches] :
    (∑ p, if reaches p then countProbability * pathGivenCount p else 0) =
      countProbability * (∑ p, if reaches p then pathGivenCount p else 0) := by
  classical
  sorry

/-- Theorem 2, integrate the first event against the lower-count probability polynomial. -/
theorem deathTransitionIntegral (rates : Finset ℕ) (coeff : ℕ → ℝ)
    (time rate : ℝ) (ht : 0 ≤ time) (hr : ∀ d ∈ rates, (d : ℝ) < rate) :
    (∫ u in 0..time,
      rate * Real.exp (-rate * u) *
        (∑ d ∈ rates, coeff d * Real.exp (-(d : ℝ) * (time-u)))) =
      ∑ d ∈ rates, (coeff d * rate / (rate - (d : ℝ))) *
        (Real.exp (-(d : ℝ) * time) - Real.exp (-rate * time)) := by
  sorry

/-- Theorem 3, projective normalization preserves updates, including zero products. -/
theorem normalizeProduct {C : Type*} [Fintype C] [Nonempty C]
    (a b : C → ℝ) (ha : ∀ c, 0 ≤ a c) (hb : ∀ c, 0 ≤ b c) :
    normalize (multiply (normalize a) (normalize b)) =
      normalize (multiply a b) := by
  sorry

/-- Theorem 3, one exact independent-locus convolution with grouped scores. -/
theorem groupedReplicateLaw {C G H : Type*} [Fintype C] [Nonempty C]
    [Fintype G] [Fintype H] (p : G → ℝ) (q : H → ℝ)
    (row : G → C → ℝ) (next : H → C → ℝ) (v : C → ℝ)
    (hr : ∀ g c, 0 ≤ row g c) (hn : ∀ h c, 0 ≤ next h c) :
    groupedDraw p q row next v = productDraw p q row next v := by
  sorry

/-- Theorem 3, unit total tie weight across distinct maximizing topologies. -/
theorem topologyTieMass {C T : Type*} [Fintype C] [Nonempty C] [Fintype T] [DecidableEq T]
    (label : C → T) (row : C → ℝ) (hpeak : 0 < scorePeak row) :
    (∑ t, tieWeight label row t) = 1 := by
  sorry

/-- Section 3, identical locus marginals can give distinct replicate winner laws. -/
theorem coupledMarginals :
    (∀ i : Fin 3,
      (∑ g : Fin 3 → Bool, if g i then alignedLaw g else 0) = 2/5 ∧
      (∑ g : Fin 3 → Bool, if g i then dispersedLaw g else 0) = 2/5) ∧
    (∑ g : Fin 3 → Bool, if 2 ≤ countA g then alignedLaw g else 0) = 2/5 ∧
    (∑ g : Fin 3 → Bool, if 2 ≤ countA g then dispersedLaw g else 0) = 3/5 := by
  sorry

end

end AugistLikelihoodChallenge
