import Mathlib

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace CertifiedIntegrationChallenge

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

def extensions (E : Finset (Fin n × Fin n)) : Finset (Ranking n) :=
  Finset.univ.filter (Extends E)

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


theorem exponent_bounds (i j k : ι) : exponent i j k ≤ 2 := by
  sorry

theorem exponent_degree (i j : ι) : (∑ k, exponent i j k) = Fintype.card ι := by
  sorry

theorem replacement_monomial (p : ι → ℝ) (i j : ι) :
    (∏ k, p k ^ exponent i j k) = replacement p i j := by
  sorry

theorem joint_nonnegative (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (h : Explanation E) (y : ι → Bool) :
    0 ≤ joint E p h y := by
  sorry

theorem joint_normalized (E : Finset (ι × ι)) (p : ι → ℝ) :
    (∑ h : Explanation E, ∑ y : ι → Bool, joint E p h y) = 1 := by
  sorry

theorem baseline_score (E : Finset (ι × ι)) (p : ι → ℝ) :
    joint E p none allSuccess = baseline p / ((E.card : ℝ) + 1) := by
  sorry

theorem rival_score (E : Finset (ι × ι)) (p : ι → ℝ) (e : {e : ι × ι // e ∈ E}) :
    joint E p (some e) allSuccess =
      replacement p e.val.1 e.val.2 / ((E.card : ℝ) + 1) := by
  sorry

theorem map_iff_order (E : Finset (ι × ι)) (p : ι → ℝ) (hp : ∀ k, 0 < p k) :
    SelectedMAP E p ↔ OrderEvent E p := by
  sorry

theorem posterior_positive (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) (h : Explanation E) : 0 < posterior E p h := by
  sorry

theorem posterior_normalized (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) : (∑ h : Explanation E, posterior E p h) = 1 := by
  sorry

theorem posterior_map_iff (E : Finset (ι × ι)) (p : ι → ℝ)
    (hp : ∀ k, 0 < p k) :
    (∀ h : Explanation E, posterior E p h ≤ posterior E p none) ↔ OrderEvent E p := by
  sorry

theorem tropical_cone_iff (E : Finset (ι × ι)) (w : ι → ℝ) :
    TropicalSelected E w ↔ ∀ e ∈ E, w e.2 ≤ w e.1 := by
  sorry

theorem extends_iff_strict (E : Finset (Fin n × Fin n))
    (hirr : ∀ e ∈ E, e.1 ≠ e.2) (σ : Ranking n) :
    Extends E σ ↔ ∀ e ∈ E, σ e.1 < σ e.2 := by
  sorry

theorem map_iff_rank (E : Finset (Fin n × Fin n)) (p : Fin n → ℝ)
    (hp : ∀ k, 0 < p k) (σ : Ranking n)
    (hrank : ∀ i j, p i ≤ p j ↔ σ i ≤ σ j) :
    SelectedMAP E p ↔ σ ∈ extensions E := by
  sorry

theorem map_mass_formula {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Finset (Fin n × Fin n)) (p : Ω → Fin n → ℝ)
    (rank : Ω → Ranking n) (huniform : UniformRank μ rank)
    (hp : ∀ᵐ ω ∂μ, ∀ k, 0 < p ω k)
    (hrank : ∀ᵐ ω ∂μ, ∀ i j, p ω i ≤ p ω j ↔ rank ω i ≤ rank ω j) :
    mapMass μ E p = (extensionCount E : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
  sorry

theorem scaled_map_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Finset (Fin n × Fin n)) (p : Ω → Fin n → ℝ)
    (rank : Ω → Ranking n) (huniform : UniformRank μ rank)
    (hp : ∀ᵐ ω ∂μ, ∀ k, 0 < p ω k)
    (hrank : ∀ᵐ ω ∂μ, ∀ i j, p ω i ≤ p ω j ↔ rank ω i ≤ rank ω j) :
    (n.factorial : ℝ≥0∞) * mapMass μ E p = (extensionCount E : ℝ≥0∞) := by
  sorry

theorem extension_count_le_factorial (E : Finset (Fin n × Fin n)) :
    extensionCount E ≤ n.factorial := by
  sorry

theorem chain_count (n : ℕ) : extensionCount (chainComparisons n) = 1 := by
  sorry

theorem chain_map_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → Fin n → ℝ) (rank : Ω → Ranking n) (huniform : UniformRank μ rank)
    (hp : ∀ᵐ ω ∂μ, ∀ k, 0 < p ω k)
    (hrank : ∀ᵐ ω ∂μ, ∀ i j, p ω i ≤ p ω j ↔ rank ω i ≤ rank ω j) :
    mapMass μ (chainComparisons n) p = (n.factorial : ℝ≥0∞)⁻¹ := by
  sorry

theorem hit_probability_bound (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (N : ℕ) :
    1 - (1 - a) ^ N ≤ (N : ℝ) * a := by
  sorry

theorem same_mass_under_uniform_ranks {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (E : Finset (Fin n × Fin n))
    (p₁ : Ω₁ → Fin n → ℝ) (p₂ : Ω₂ → Fin n → ℝ)
    (rank₁ : Ω₁ → Ranking n) (rank₂ : Ω₂ → Ranking n)
    (hu₁ : UniformRank μ₁ rank₁) (hu₂ : UniformRank μ₂ rank₂)
    (hp₁ : ∀ᵐ ω ∂μ₁, ∀ k, 0 < p₁ ω k)
    (hp₂ : ∀ᵐ ω ∂μ₂, ∀ k, 0 < p₂ ω k)
    (hr₁ : ∀ᵐ ω ∂μ₁, ∀ i j, p₁ ω i ≤ p₁ ω j ↔ rank₁ ω i ≤ rank₁ ω j)
    (hr₂ : ∀ᵐ ω ∂μ₂, ∀ i j, p₂ ω i ≤ p₂ ω j ↔ rank₂ ω i ≤ rank₂ ω j) :
    mapMass μ₁ E p₁ = mapMass μ₂ E p₂ := by
  sorry

end CertifiedIntegrationChallenge
