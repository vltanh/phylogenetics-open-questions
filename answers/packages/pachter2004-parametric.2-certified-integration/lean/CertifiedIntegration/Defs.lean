import Mathlib

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace CertifiedIntegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One baseline explanation and one rival per supplied order comparison. -/
abbrev Explanation (E : Finset (ι × ι)) := Option {e : ι × ι // e ∈ E}

def baseline (p : ι → ℝ) : ℝ := ∏ k, p k

/-- Replace the success parameter in slot `j` by the parameter of slot `i`. -/
def replacement (p : ι → ℝ) (i j : ι) : ℝ :=
  p i * ∏ k ∈ Finset.univ.erase j, p k

def exponent (i j k : ι) : ℕ :=
  (if k = j then 0 else 1) + (if k = i then 1 else 0)

def slotParameter (E : Finset (ι × ι)) (p : ι → ℝ)
    (h : Explanation E) (k : ι) : ℝ :=
  match h with
  | none => p k
  | some e => if k = e.val.2 then p e.val.1 else p k

def bernoulliMass (t : ℝ) : Bool → ℝ
  | true => t
  | false => 1 - t

def likelihood (E : Finset (ι × ι)) (p : ι → ℝ)
    (h : Explanation E) (y : ι → Bool) : ℝ :=
  ∏ k, bernoulliMass (slotParameter E p h k) (y k)

/-- Uniform latent state, with conditionally independent Bernoulli observations. -/
def joint (E : Finset (ι × ι)) (p : ι → ℝ)
    (h : Explanation E) (y : ι → Bool) : ℝ :=
  likelihood E p h y / ((E.card : ℝ) + 1)

def allSuccess : ι → Bool := fun _ => true

def evidenceProbability (E : Finset (ι × ι)) (p : ι → ℝ) : ℝ :=
  ∑ h : Explanation E, joint E p h allSuccess

def posterior (E : Finset (ι × ι)) (p : ι → ℝ)
    (h : Explanation E) : ℝ :=
  joint E p h allSuccess / evidenceProbability E p

/-- The baseline is a MAP explanation; ties are allowed. -/
def SelectedMAP (E : Finset (ι × ι)) (p : ι → ℝ) : Prop :=
  ∀ h : Explanation E, joint E p h allSuccess ≤ joint E p none allSuccess

def OrderEvent (E : Finset (ι × ι)) (p : ι → ℝ) : Prop :=
  ∀ e ∈ E, p e.1 ≤ p e.2

def tropicalBase (w : ι → ℝ) : ℝ := ∑ k, w k

def tropicalRival (w : ι → ℝ) (i j : ι) : ℝ :=
  w i + ∑ k ∈ Finset.univ.erase j, w k

def TropicalSelected (E : Finset (ι × ι)) (w : ι → ℝ) : Prop :=
  ∀ e ∈ E, tropicalBase w ≤ tropicalRival w e.1 e.2

variable {n : ℕ}

/-- A ranking assigns distinct integer ranks to the coordinates. -/
abbrev Ranking (n : ℕ) := Equiv.Perm (Fin n)

def Extends (E : Finset (Fin n × Fin n)) (σ : Ranking n) : Prop :=
  ∀ e ∈ E, σ e.1 ≤ σ e.2

def extensions (E : Finset (Fin n × Fin n)) : Finset (Ranking n) := by
  classical
  exact Finset.univ.filter (Extends E)

def extensionCount (E : Finset (Fin n × Fin n)) : ℕ := (extensions E).card

def chainComparisons (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1.val + 1 = e.2.val)

/-- This is a measure of the actual monomial MAP event, not a definition by counting. -/
def mapMass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Finset (Fin n × Fin n)) (p : Ω → Fin n → ℝ) : ℝ≥0∞ :=
  μ {ω | SelectedMAP E (p ω)}

/-- The explicit probability interface: measurable rank fibers of equal mass.
Exchangeability and absence of ties supply this classical hypothesis. -/
def UniformRank {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (rank : Ω → Ranking n) : Prop :=
  (∀ σ, MeasurableSet {ω | rank ω = σ}) ∧
  (∀ σ, μ {ω | rank ω = σ} = (n.factorial : ℝ≥0∞)⁻¹)

end CertifiedIntegration
