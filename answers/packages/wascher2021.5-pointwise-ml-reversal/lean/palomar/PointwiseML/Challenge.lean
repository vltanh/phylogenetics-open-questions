module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace PointwiseML

noncomputable section

abbrev DNA := Fin 4

/-- JC transition parameterized by its fidelity, not by a branch length. -/
def jcTransition (a : ℝ) (x y : DNA) : ℝ :=
  if x = y then (1 + 3 * a) / 4 else (1 - a) / 4

/-- Agreement probability for a quartet with cherries 01 and 23.
The factor 4 for the possible common nucleotide cancels the stationary 1/4. -/
def agreement (a b c d e : ℝ) : ℝ :=
  ∑ x : DNA, ∑ y : DNA,
    jcTransition a x 0 * jcTransition b x 0 * jcTransition e x y *
      jcTransition c y 0 * jcTransition d y 0

def quadraticCoefficient (a b c d e : ℝ) : ℝ :=
  3 * (a * b + c * d) + 3 * e * (a + b) * (c + d)

def cubicCoefficient (a b c d e : ℝ) : ℝ :=
  6 * e * (a * b * c + a * b * d + a * c * d + b * c * d)

def quarticCoefficient (a b c d e : ℝ) : ℝ :=
  (9 + 12 * e) * a * b * c * d

def agreementPolynomial (a b c d e : ℝ) : ℝ :=
  (1 + quadraticCoefficient a b c d e + cubicCoefficient a b c d e +
    quarticCoefficient a b c d e) / 64

/-- Probability of a specified constant alignment of length k on one genealogy. -/
def constantAlignment (a b c d e : ℝ) (k : ℕ) : ℝ :=
  (agreement a b c d e / 4) ^ k

/-- Timed ranked-genealogy density on the event that all mergers occur after T.
Each of the three specified pair mergers has rate rate. -/
def lateDensity (rate η T t₁ t₂ t₃ : ℝ) : ℝ :=
  rate ^ 3 * Real.exp (-2 * rate * η - 6 * rate * (t₁ - T) -
    3 * rate * (t₂ - t₁) - rate * (t₃ - t₂))

/-- No gene merger before the older root, for m independent loci. -/
def lateMass (rate η Δ : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) * (2 * rate * η + 6 * rate * Δ))

/-- Integrated hazard differences on the three possible compatible histories.
There are zero, one, or two permitted cherry mergers in the older interval.
x,y are merger times measured from its beginning. -/
def hazardGap (rate η Δ : ℝ) (mergers : Fin 3) (x y : ℝ) : ℝ :=
  if mergers = 0 then 6 * rate * Δ
  else if mergers = 1 then rate * (6 * Δ - 2 * η + 2 * x)
  else rate * (6 * Δ - 3 * η + 2 * x + y)

/-- Actual available-pair exposure under the younger species tree, up to the
older root. Before the older cherry interval: 2η+6(Δ−η). Within it: 6,3,1
available pairs after zero, one, or two gene mergers. -/
def youngerExposure (rate η Δ : ℝ) (mergers : Fin 3) (x y : ℝ) : ℝ :=
  rate * (2 * η + 6 * (Δ - η) +
    if mergers = 0 then 6 * η
    else if mergers = 1 then 6 * x + 3 * (η - x)
    else 6 * x + 3 * (y - x) + (η - y))

/-- Under the older tree only the two prescribed cherry pairs may merge:
2,1,0 available pairs after zero, one, or two permitted mergers. -/
def olderExposure (rate η : ℝ) (mergers : Fin 3) (x y : ℝ) : ℝ :=
  rate * (if mergers = 0 then 2 * η
    else if mergers = 1 then 2 * x + (η - x)
    else 2 * x + (y - x))

/-- A killed Kingman chain: zero permitted cherry mergers. -/
def killed₀ (rate t : ℝ) : ℝ := Real.exp (-6 * rate * t)

/-- A killed Kingman chain: exactly one permitted cherry merger. -/
def killed₁ (rate t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (Real.exp (-3 * rate * t) - Real.exp (-6 * rate * t))

/-- A killed Kingman chain: both permitted disjoint cherry mergers. -/
def killed₂ (rate t : ℝ) : ℝ :=
  (1 / 5 : ℝ) * Real.exp (-rate * t) - (1 / 3 : ℝ) * Real.exp (-3 * rate * t) +
    (2 / 15 : ℝ) * Real.exp (-6 * rate * t)

def cherrySurvival (rate t : ℝ) : ℝ :=
  killed₀ rate t + killed₁ rate t + killed₂ rate t

/-- Exact one-locus compatible-support probability when Δ≥η. -/
def compatibilityMass (rate η Δ : ℝ) : ℝ :=
  Real.exp (4 * rate * η - 6 * rate * Δ) * cherrySurvival rate η

def geneRisk (rate η Δ : ℝ) (m : ℕ) : ℝ := compatibilityMass rate η Δ ^ m

/-- Kingman expected length from k=4 ancestral lineages. -/
def postRootLengthBound (rate : ℝ) : ℝ :=
  4 / (6 * rate) + 3 / (3 * rate) + 2 / rate

def totalLengthBound (rate T : ℝ) : ℝ := 4 * T + postRootLengthBound rate

def witnessDuration (ε : ℝ) (m : ℕ) : ℝ := ε / (16 * (m : ℝ))

def witnessRate (ε : ℝ) (S : ℕ) : ℝ := 3 * ε / (46 * (S : ℝ))

end

end PointwiseML
-- END SHARED DEFINITIONS

open PointwiseML MeasureTheory Set

namespace PointwiseMLChallenge

theorem agreement_polynomial (a b c d e : ℝ) :
    agreement a b c d e = agreementPolynomial a b c d e := by
  sorry

theorem agreement_positive {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    0 < agreement a b c d e := by
  sorry

theorem agreement_le_one {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he1 : e ≤ 1) :
    agreement a b c d e ≤ 1 := by
  sorry

theorem agreement_retention_bound {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he1 : e ≤ 1) :
    a * b * e * c * d ≤ agreement a b c d e := by
  sorry

theorem agreement_shift_polynomial (a b c d e r : ℝ) :
    agreement (r * a) (r * b) (r * c) (r * d) e =
      (1 + quadraticCoefficient a b c d e * r ^ 2 +
        cubicCoefficient a b c d e * r ^ 3 +
        quarticCoefficient a b c d e * r ^ 4) / 64 := by
  sorry

theorem agreement_shift_lt {a b c d e r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hr1 : r < 1) :
    agreement (r * a) (r * b) (r * c) (r * d) e < agreement a b c d e := by
  sorry

theorem constant_alignment_shift_lt {a b c d e r : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hr1 : r < 1) (hk : k ≠ 0) :
    constantAlignment (r * a) (r * b) (r * c) (r * d) e k <
      constantAlignment a b c d e k := by
  sorry

theorem fidelity_shift (ν Δ t : ℝ) :
    Real.exp (-ν * (t + Δ)) = Real.exp (-ν * Δ) * Real.exp (-ν * t) := by
  sorry

theorem fidelity_strict_range {ν Δ : ℝ} (hν : 0 < ν) (hΔ : 0 < Δ) :
    0 < Real.exp (-ν * Δ) ∧ Real.exp (-ν * Δ) < 1 := by
  sorry

theorem physical_agreement_retention {ν a b c d e : ℝ}
    (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Real.exp (-ν * (a + b + c + d + e)) ≤
      agreement (Real.exp (-ν * a)) (Real.exp (-ν * b))
        (Real.exp (-ν * c)) (Real.exp (-ν * d)) (Real.exp (-ν * e)) := by
  sorry

theorem late_density_ratio (rate η T Δ t₁ t₂ t₃ : ℝ) :
    lateDensity rate η (T + Δ) t₁ t₂ t₃ =
      Real.exp (6 * rate * Δ) * lateDensity rate η T t₁ t₂ t₃ := by
  sorry

theorem late_density_strict {rate η T Δ t₁ t₂ t₃ : ℝ}
    (hrate : 0 < rate) (hΔ : 0 < Δ) :
    lateDensity rate η T t₁ t₂ t₃ < lateDensity rate η (T + Δ) t₁ t₂ t₃ := by
  sorry

theorem compatible_hazard_gap_positive {rate η Δ x y : ℝ}
    (hrate : 0 < rate) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mergers : Fin 3) : 0 < hazardGap rate η Δ mergers x y := by
  sorry

theorem hazard_gap_identity (rate η Δ x y : ℝ) (mergers : Fin 3) :
    youngerExposure rate η Δ mergers x y - olderExposure rate η mergers x y =
      hazardGap rate η Δ mergers x y := by
  sorry

theorem compatible_density_ratio (rate η Δ x y c : ℝ) (mergers : Fin 3) :
    c * Real.exp (-olderExposure rate η mergers x y) =
      Real.exp (hazardGap rate η Δ mergers x y) *
        (c * Real.exp (-youngerExposure rate η Δ mergers x y)) := by
  sorry

theorem compatible_density_strict {rate η Δ x y f : ℝ}
    (hrate : 0 < rate) (hη : 0 < η) (hΔ : η ≤ Δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 < f) (mergers : Fin 3) :
    f < Real.exp (hazardGap rate η Δ mergers x y) * f := by
  sorry

theorem killed_chain_initial (rate : ℝ) :
    killed₀ rate 0 = 1 ∧ killed₁ rate 0 = 0 ∧ killed₂ rate 0 = 0 := by
  sorry

theorem killed_chain_derivatives (rate t : ℝ) :
    HasDerivAt (killed₀ rate) (-6 * rate * killed₀ rate t) t ∧
    HasDerivAt (killed₁ rate) (2 * rate * killed₀ rate t - 3 * rate * killed₁ rate t) t ∧
    HasDerivAt (killed₂ rate) (rate * killed₁ rate t - rate * killed₂ rate t) t := by
  sorry

theorem killed_chain_unique (rate : ℝ) (p₀ p₁ p₂ : ℝ → ℝ)
    (hinit : p₀ 0 = 1 ∧ p₁ 0 = 0 ∧ p₂ 0 = 0)
    (h₀ : ∀ t, HasDerivAt p₀ (-6 * rate * p₀ t) t)
    (h₁ : ∀ t, HasDerivAt p₁ (2 * rate * p₀ t - 3 * rate * p₁ t) t)
    (h₂ : ∀ t, HasDerivAt p₂ (rate * p₁ t - rate * p₂ t) t) :
    p₀ = killed₀ rate ∧ p₁ = killed₁ rate ∧ p₂ = killed₂ rate := by
  sorry

theorem cherry_survival_expansion (rate t : ℝ) :
    cherrySurvival rate t =
      (1 / 5 : ℝ) * Real.exp (-rate * t) +
      (1 / 3 : ℝ) * Real.exp (-3 * rate * t) +
      (7 / 15 : ℝ) * Real.exp (-6 * rate * t) := by
  sorry

theorem cherry_survival_lower {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 ≤ t) :
    Real.exp (-6 * rate * t) ≤ cherrySurvival rate t := by
  sorry

theorem compatibility_mass_expansion (rate η Δ : ℝ) :
    compatibilityMass rate η Δ =
      (1 / 5 : ℝ) * Real.exp (3 * rate * η - 6 * rate * Δ) +
      (1 / 3 : ℝ) * Real.exp (rate * η - 6 * rate * Δ) +
      (7 / 15 : ℝ) * Real.exp (-2 * rate * η - 6 * rate * Δ) := by
  sorry

theorem compatibility_mass_positive (rate η Δ : ℝ) : 0 < compatibilityMass rate η Δ := by
  sorry

theorem compatibility_mass_le_one {rate η Δ : ℝ}
    (hrate : 0 ≤ rate) (hη : 0 ≤ η) (hΔ : η ≤ Δ) :
    compatibilityMass rate η Δ ≤ 1 := by
  sorry

theorem gene_risk_late_lower {rate η Δ : ℝ} (m : ℕ)
    (hrate : 0 ≤ rate) (hη : 0 ≤ η) : lateMass rate η Δ m ≤ geneRisk rate η Δ m := by
  sorry

theorem post_root_length_exact {rate : ℝ} (hrate : rate ≠ 0) :
    postRootLengthBound rate = 11 / (3 * rate) := by
  sorry

theorem smaller_post_root_bounds {rate : ℝ} (hrate : 0 < rate) :
    0 ≤ postRootLengthBound rate ∧ 2 / rate ≤ postRootLengthBound rate ∧
      3 / rate ≤ postRootLengthBound rate := by
  sorry

theorem exponential_tail {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure r).real (Set.Ioi t) = Real.exp (-r * t) := by
  sorry

theorem late_survival_product {rate η Δ : ℝ}
    (hrate : 0 < rate) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) :
    ((ProbabilityTheory.expMeasure rate).real (Set.Ioi η)) ^ 2 *
      (ProbabilityTheory.expMeasure (6 * rate)).real (Set.Ioi Δ) = lateMass rate η Δ 1 := by
  sorry

theorem ml_error_is_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Set Ω) (f₀ f₁ : Ω → ℝ)
    (h₀ : ∀ x, 0 ≤ f₀ x)
    (hwin : ∀ x ∈ C, f₀ x < f₁ x)
    (hzero : ∀ x ∉ C, f₁ x = 0) :
    P.real {x | f₀ x < f₁ x} = P.real C := by
  sorry

theorem integral_strict_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f g : Ω → ℝ)
    (hf : Integrable f P) (hg : Integrable g P) (hlt : ∀ x, f x < g x) :
    (∫ x, f x ∂P) < ∫ x, g x ∂P := by
  sorry

theorem integral_positive_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : Integrable f P) (hpos : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂P := by
  sorry

theorem constant_locus_likelihood_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a b c d e : Ω → ℝ) {r : ℝ} {k : ℕ}
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) (hc : ∀ x, 0 < c x)
    (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x)
    (hr : 0 < r) (hr1 : r < 1) (hk : k ≠ 0)
    (hnew : Integrable (fun x => constantAlignment
      (r * a x) (r * b x) (r * c x) (r * d x) (e x) k) P)
    (hold : Integrable (fun x => constantAlignment (a x) (b x) (c x) (d x) (e x) k) P) :
    (∫ x, constantAlignment (r * a x) (r * b x) (r * c x) (r * d x) (e x) k ∂P) <
      ∫ x, constantAlignment (a x) (b x) (c x) (d x) (e x) k ∂P := by
  sorry

theorem constant_multilocus_likelihood_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (younger older : ι → ℝ) (hpos : ∀ i, 0 < older i)
    (hlt : ∀ i, older i < younger i) :
    (∏ i, older i) < ∏ i, younger i := by
  sorry

theorem conditional_locus_failure_bound {ν L q : ℝ} (k : ℕ)
    (hretain : Real.exp (-ν * L) ≤ q) :
    1 - q ^ k ≤ ν * (k : ℝ) * L := by
  sorry

theorem physical_locus_failure_bound {ν a b c d e : ℝ} (k : ℕ)
    (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    1 - agreement (Real.exp (-ν * a)) (Real.exp (-ν * b))
      (Real.exp (-ν * c)) (Real.exp (-ν * d)) (Real.exp (-ν * e)) ^ k ≤
      ν * (k : ℝ) * (a + b + c + d + e) := by
  sorry

theorem locus_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L q : Ω → ℝ) (ν : ℝ) (k : ℕ)
    (hL : Integrable L P) (hq : Integrable (fun x => q x ^ k) P)
    (hretain : ∀ x, Real.exp (-ν * L x) ≤ q x) :
    1 - (∫ x, q x ^ k ∂P) ≤ ν * (k : ℝ) * (∫ x, L x ∂P) := by
  sorry

theorem product_failure_le_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i) := by
  sorry

theorem multilocus_failure_bound {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (k : ι → ℕ) {ν C : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hfailure : ∀ i ∈ s, 1 - p i ≤ ν * (k i : ℝ) * C) :
    1 - ∏ i ∈ s, p i ≤ ν * (∑ i ∈ s, (k i : ℝ)) * C := by
  sorry

theorem ml_error_bound_by_nonconstant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω) (hC : MeasurableSet C)
    (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₁ x < f₀ x) :
    P.real {x | f₀ x ≤ f₁ x} ≤ 1 - P.real C := by
  sorry

theorem ml_error_zero_on_winning_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω) (hC : MeasurableSet C)
    (hfull : P.real C = 1) (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₀ x < f₁ x) :
    P.real {x | f₁ x ≤ f₀ x} = 0 := by
  sorry

theorem ml_error_lower_on_losing_constant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω)
    (f₀ f₁ : Ω → ℝ) (hwin : ∀ x ∈ C, f₁ x < f₀ x) :
    P.real C ≤ P.real {x | f₁ x < f₀ x} := by
  sorry

theorem witness_parameters {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S) :
    0 < witnessDuration ε m ∧ witnessDuration ε m < 1 ∧
      0 < witnessRate ε S := by
  sorry

theorem witness_sequence_bound {ε : ℝ} {S : ℕ} (hS : 0 < S) :
    witnessRate ε S * (S : ℝ) * totalLengthBound 1 1 = ε / 2 := by
  sorry

theorem witness_gene_bound {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m := by
  sorry

theorem arbitrary_pointwise_separation {ε Rseq : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S)
    (hseq : Rseq ≤ witnessRate ε S * (S : ℝ) * totalLengthBound 1 1) :
    0 < witnessDuration ε m ∧ witnessDuration ε m < 1 ∧
      0 < witnessRate ε S ∧
      1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m ∧
      Rseq < ε := by
  sorry

theorem witness_older_sequence_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m S : ℕ} (hm : 0 < m) (hS : 0 < S) :
    witnessRate ε S * (S : ℝ) *
      (totalLengthBound 1 1 + 4 * witnessDuration ε m) < ε := by
  sorry

theorem arbitrary_risk_crossing {ε Rseq₀ Rseq₁ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {m S : ℕ} (hm : 0 < m) (hS : 0 < S)
    (hseq₀ : Rseq₀ ≤ witnessRate ε S * (S : ℝ) * totalLengthBound 1 1)
    (hseq₁ : 1 - witnessRate ε S * (S : ℝ) *
      (totalLengthBound 1 1 + 4 * witnessDuration ε m) ≤ Rseq₁) :
    1 - ε < geneRisk 1 (witnessDuration ε m) (witnessDuration ε m) m ∧
      Rseq₀ < ε ∧ 1 - ε < Rseq₁ := by
  sorry

end PointwiseMLChallenge
