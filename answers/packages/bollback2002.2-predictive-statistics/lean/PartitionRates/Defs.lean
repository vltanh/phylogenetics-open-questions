module

public import Mathlib

@[expose] public section

open scoped BigOperators Classical

namespace PartitionRates

noncomputable section

variable {Slot Pattern Group Parameter Outcome : Type*}

def counts [Fintype Slot] (sample : Slot → Pattern) (x : Pattern) : ℕ :=
  (Finset.univ.filter fun j => sample j = x).card

def allocations [Fintype Slot] [Fintype Pattern] (pool : Slot → Pattern) :
    Finset (Slot → Pattern) :=
  Finset.univ.filter fun sample => counts sample = counts pool

def table [Fintype Slot] (group : Slot → Group) (sample : Slot → Pattern)
    (k : Group) (x : Pattern) : ℕ :=
  (Finset.univ.filter fun j => group j = k ∧ sample j = x).card

def groupSize [Fintype Slot] (group : Slot → Group) (k : Group) : ℕ :=
  (Finset.univ.filter fun j => group j = k).card

def likelihood [Fintype Slot] (p : Pattern → ℝ) (sample : Slot → Pattern) : ℝ :=
  ∏ j, p (sample j)

def normalize (support : Finset Outcome) (weight : Outcome → ℝ) (y : Outcome) : ℝ :=
  if y ∈ support then weight y / ∑ z ∈ support, weight z else 0

def poolLaw [Fintype Slot] [Fintype Pattern] (pool : Slot → Pattern) :
    (Slot → Pattern) → ℝ :=
  normalize (allocations pool) (fun _ => 1)

def expected [Fintype Outcome] (law value : Outcome → ℝ) : ℝ :=
  ∑ y, law y * value y

def above [Fintype Outcome] (law score : Outcome → ℝ) (value : ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => value < score y), law y

def tied [Fintype Outcome] (law score : Outcome → ℝ) (value : ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => score y = value), law y

/-- Rejection probability after integrating the uniform random tie breaker. -/
def reject [Fintype Outcome] (law score : Outcome → ℝ) (α : ℝ) (y : Outcome) : ℝ :=
  if tied law score (score y) = 0 then 0 else
    max 0 (min 1 ((α - above law score (score y)) / tied law score (score y)))

def pooledPosterior [Fintype Slot] [Fintype Parameter] (prior : Parameter → ℝ)
    (p : Parameter → ℝ → Pattern → ℝ) (pool : Slot → Pattern) (θ : Parameter) : ℝ :=
  normalize Finset.univ (fun η => prior η * likelihood (p η 0) pool) θ

def posteriorScore [Fintype Slot] [Fintype Parameter] (prior : Parameter → ℝ)
    (p : Parameter → ℝ → Pattern → ℝ) (pool : Slot → Pattern) (x : Pattern) : ℝ :=
  expected (pooledPosterior prior p pool) (fun θ => deriv (fun u => Real.log (p θ u x)) 0)

def directionalScore [Fintype Slot] (coefficient : Slot → ℝ)
    (siteScore : Pattern → ℝ) (sample : Slot → Pattern) : ℝ :=
  ∑ j, coefficient j * siteScore (sample j)

def alternativeWeight [Fintype Slot] [Fintype Parameter] (prior : Parameter → ℝ)
    (p : Parameter → ℝ → Pattern → ℝ) (coefficient : Slot → ℝ)
    (h : ℝ) (sample : Slot → Pattern) : ℝ :=
  ∑ θ, prior θ * ∏ j, p θ (coefficient j * h) (sample j)

def uniformMean [Fintype Outcome] (value : Outcome → ℝ) : ℝ :=
  (∑ y, value y) / Fintype.card Outcome

def permutationScore {n : ℕ} (coefficient score : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ j, coefficient j * score (σ j)

def mismatch {Mode : Type*} [Fintype Mode] (weight decay : Mode → ℝ)
    (distance rate : ℝ) : ℝ :=
  1 - ∑ i, weight i * Real.exp (-(rate * distance * decay i))

def MismatchSlots (size : Group → ℕ) : Type _ :=
  Σ k, Fin (size k)

instance [Fintype Group] (size : Group → ℕ) : Fintype (MismatchSlots size) :=
  inferInstanceAs (Fintype (Σ k, Fin (size k)))

def mismatchMean (size : Group → ℕ) (data : MismatchSlots size → Bool) (k : Group) : ℝ :=
  (∑ i : Fin (size k), if data ⟨k, i⟩ = true then (1 : ℝ) else 0) / size k

def mismatchRange [Fintype Group] (size : Group → ℕ)
    (data : MismatchSlots size → Bool) : ℝ :=
  let values := Finset.univ.image fun pair : Group × Group =>
    |mismatchMean size data pair.1 - mismatchMean size data pair.2|
  (insert 0 values).sup' (by simp) id

def mismatchTail [Fintype Group] (size : Group → ℕ)
    (data : MismatchSlots size → Bool) : ℝ :=
  above (poolLaw data) (mismatchRange size) (mismatchRange size data) +
    tied (poolLaw data) (mismatchRange size) (mismatchRange size data)

def mismatchPower [Fintype Group] (size : Group → ℕ) (p : Group → ℝ) (α : ℝ) : ℝ :=
  ∑ y : MismatchSlots size → Bool,
    if mismatchTail size y ≤ α then
      ∏ j : MismatchSlots size, if y j = true then p j.1 else 1 - p j.1
    else 0

end

end PartitionRates
