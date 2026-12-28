module
public import Mathlib
@[expose] public noncomputable section

open scoped BigOperators
open Filter

namespace RandomTreeDistance

abbrev Pattern (sites : ℕ) := Fin sites → Bool

/-- `true` denotes agreement at the two chosen leaves at one site. -/
def siteSign (agreement : Bool) : ℝ := if agreement then 1 else -1

noncomputable def agreeCount {sites : ℕ} (x : Pattern sites) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

noncomputable def empiricalCorrelation {sites : ℕ} (x : Pattern sites) : ℝ :=
  2 * (agreeCount x : ℝ) / (sites : ℝ) - 1

/-- A guarded logarithm for a single empirical distance. The diagonal of a
    distance matrix is supplied separately. -/
noncomputable def empiricalDistance {sites : ℕ} (x : Pattern sites) : Option ℝ :=
  if 0 < sites ∧ 0 < empiricalCorrelation x then
    some (-(1 / 2 : ℝ) * Real.log (empiricalCorrelation x))
  else none

noncomputable def majorityPatterns (sites : ℕ) : Finset (Pattern sites) :=
  Finset.univ.filter (fun x => sites < 2 * agreeCount x)

noncomputable def fairExpectation (sites : ℕ) (value : Pattern sites → ℝ) : ℝ :=
  (∑ x : Pattern sites, value x) / (2 : ℝ) ^ sites

noncomputable def likelihood {sites : ℕ} (r : ℝ) (x : Pattern sites) : ℝ :=
  ∏ i : Fin sites, (1 + r * siteSign (x i))

noncomputable def positiveProbability (sites : ℕ) (r : ℝ) : ℝ :=
  (∑ x ∈ majorityPatterns sites, likelihood r x) / (2 : ℝ) ^ sites

noncomputable def upper (sites : ℕ) (r : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * Real.sqrt ((1 + r ^ 2) ^ sites - 1)

noncomputable def rateExponent (flip : ℝ) : ℝ := -Real.log (1 - 2 * flip)

/-- The law over tree topologies, with rates fixed once the topology is drawn.
    `success` is the site-conditional probability of exact recovery. `correlation`
    is for a diameter pair selected from the tree before observing the sites. -/
structure Experiment where
  modelCount : ℕ → ℕ
  weight : (n : ℕ) → Fin (modelCount n) → ℝ
  diameter : (n : ℕ) → Fin (modelCount n) → ℕ
  correlation : (n : ℕ) → Fin (modelCount n) → ℝ
  success : (n : ℕ) → Fin (modelCount n) → ℕ → ℝ
  weight_nonneg : ∀ n t, 0 ≤ weight n t
  weight_sum : ∀ n, ∑ t : Fin (modelCount n), weight n t = 1
  success_bounds : ∀ n t sites, 0 ≤ success n t sites ∧ success n t sites ≤ 1
  finite_required : ∀ n t sites, 0 < sites →
    success n t sites ≤ positiveProbability sites (correlation n t)

noncomputable def Experiment.jointSuccess (exp : Experiment) (n sites : ℕ) : ℝ :=
  ∑ t : Fin (exp.modelCount n), exp.weight n t * exp.success n t sites

noncomputable def Experiment.shortMass (exp : Experiment) (n : ℕ) (d : ℝ) : ℝ :=
  ∑ t ∈ (Finset.univ.filter (fun t : Fin (exp.modelCount n) =>
    (exp.diameter n t : ℝ) < d)), exp.weight n t

def Experiment.correlationBound (exp : Experiment) (f : ℕ → ℝ) : Prop :=
  ∀ n t, 0 < f n → f n < 1 / 2 →
    0 ≤ exp.correlation n t ∧ exp.correlation n t ≤ (1 - 2 * f n) ^ exp.diameter n t

/-- Uniform version of the sufficient bound in Erdős et al., Part II, Eq. (37).
    The named algorithms provide this hypothesis on the high-accuracy event. -/
def Experiment.sufficientBound (exp : Experiment) (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n t (sites : ℕ), 4 ≤ n → 0 < f n → f n ≤ g n → g n < 1 / 2 →
    C * Real.log n / ((f n) ^ 2 * (1 - 2 * g n) ^ (2 * exp.diameter n t)) ≤ (sites : ℝ) →
    1 - C / (n : ℝ) ^ 2 ≤ exp.success n t sites

/-- The upper quantiles, nonvanishing upper tails, and lower quantiles used for
    the uniform law. These are supplied by the random-tree results cited in §3. -/
def Experiment.uniformDiameterFacts (exp : Experiment) : Prop :=
  (∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
    1 - η ≤ exp.shortMass n (B * Real.sqrt n)) ∧
  (∀ B : ℝ, 0 < B → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
    exp.shortMass n (B * Real.sqrt n) ≤ 1 - η) ∧
  (∀ η : ℝ, 0 < η → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
    exp.shortMass n (b * Real.sqrt n) ≤ η)

/-- Part II, Theorem 13(ii), for root-suppressed Yule–Harding trees. -/
def Experiment.yuleDiameterFacts (exp : Experiment) : Prop :=
  ∃ b B : ℝ, 0 < b ∧ b < B ∧
    Tendsto (fun n : ℕ => exp.shortMass n (b * Real.log n)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => exp.shortMass n (B * Real.log n)) atTop (nhds 1)

end RandomTreeDistance
