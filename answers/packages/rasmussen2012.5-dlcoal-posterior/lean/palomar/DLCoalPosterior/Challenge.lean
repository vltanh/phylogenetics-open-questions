import Mathlib

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace DLCoalPosteriorChallenge

/-- A vector of descendant copy counts on a fixed set of species. -/
abbrev Copies (m : ℕ) := Fin m → ℕ
abbrev CountTable (m : ℕ) := Copies m → ℝ

def totalCopies {m : ℕ} (v : Copies m) : ℕ := ∑ i, v i

def zeroMass {m : ℕ} (v : Copies m) : ℝ :=
  if v = 0 then 1 else 0

/-- Coefficient of the product of two formal probability generating functions. -/
def convolve {m : ℕ} (first second : CountTable m) (v : Copies m) : ℝ :=
  ∑ u : (i : Fin m) → Fin (v i + 1),
    first (fun i => (u i).val) * second (fun i => v i - (u i).val)

def convolutionPower {m : ℕ} (g : CountTable m) : ℕ → CountTable m
  | 0 => zeroMass
  | k + 1 => convolve g (convolutionPower g k)

/-- λ times integrated growth is λη, including at critical birth and death rates. -/
def bridgeScale (birth eta mark : ℝ) : ℝ := 1 + birth * eta * mark

def survival (birth eta growth mark : ℝ) : ℝ :=
  growth * mark / bridgeScale birth eta mark

def splitParameter (birth eta mark : ℝ) : ℝ :=
  1 - (bridgeScale birth eta mark)⁻¹

def markedCount (birth eta growth mark : ℝ) : ℕ → ℝ
  | 0 => 1 - survival birth eta growth mark
  | k + 1 =>
      survival birth eta growth mark *
          (1 - splitParameter birth eta mark) * (splitParameter birth eta mark) ^ k

def positiveEndpoint {m : ℕ} (g : CountTable m) (v : Copies m) : ℝ :=
  if v = 0 then 0 else g v / (1 - g 0)

/-- Equation (1) of the manuscript, evaluated on the finite allocation box. -/
def bridgeCoefficient {m : ℕ} (birth eta growth : ℝ) (g : CountTable m)
    (v : Copies m) : ℝ :=
  let mark := 1 - g 0
  markedCount birth eta growth mark 0 * zeroMass v +
    ∑ k ∈ Finset.Icc 1 (totalCopies v),
      markedCount birth eta growth mark k *
        convolutionPower (positiveEndpoint g) k v

/-- The original single-population birth–death pgf, composed with the endpoint pgf.
Multiplying away the denominator gives this coefficient identity. -/
def rawComposition {m : ℕ} (birth eta growth : ℝ) (g f : CountTable m) : Prop :=
  let p₀ := markedCount birth eta growth 1 0
  let q := splitParameter birth eta 1
  ∀ v, f v - q * convolve g f v =
    p₀ * zeroMass v + ((1 - p₀) * (1 - q) - p₀ * q) * g v

theorem marked_bridge_coefficients {m : ℕ} (birth eta growth : ℝ)
    (g f : CountTable m)
    (hbirth : 0 ≤ birth) (heta : 0 ≤ eta)
    (hgrowth : 0 ≤ growth ∧ growth ≤ bridgeScale birth eta 1)
    (hg : ∀ v, 0 ≤ g v) (hprob : (∑' v, g v) = 1)
    (hraw : rawComposition birth eta growth g f) :
    ∀ v, f v = bridgeCoefficient birth eta growth g v := by
  sorry

/-- Joint density for Yule waiting times at prescribed ordered birth instants,
followed by no further event before the end of the transformed edge. -/
def waitingDensity : ℕ → ℝ → List ℝ → ℝ → ℝ
  | k, previous, [], ending => Real.exp (-(k : ℝ) * (ending - previous))
  | k, previous, next :: rest, ending =>
      (k : ℝ) * Real.exp (-(k : ℝ) * (next - previous)) *
        waitingDensity (k + 1) next rest ending

theorem bridge_order_statistic_density (times : List ℝ) (ending : ℝ)
    (hending : 0 < ending) (hordered : times.Pairwise (· < ·))
    (hinside : ∀ t ∈ times, 0 < t ∧ t < ending) :
    waitingDensity 1 0 times ending /
        (Real.exp (-ending) * (1 - Real.exp (-ending)) ^ times.length) =
      (times.length.factorial : ℝ) *
        (times.map (fun t => Real.exp t / (Real.exp ending - 1))).prod := by
  sorry

/-- One coalescent segment is supplied with its pure-death lineage-count kernel. -/
abbrev CountKernel := ℕ → ℕ → ℝ
abbrev Config (n : ℕ) := Finset (Fin n)

def compatibleMerge {n : ℕ} (parent : Fin n → Option (Fin n))
    (active : Config n) (pair : Fin n × Fin n) : Option (Config n) :=
  let (l, r) := pair
  if l < r ∧ l ∈ active ∧ r ∈ active then
    match parent l, parent r with
    | some p, some q =>
        if p = q ∧ p ∉ active then some (insert p ((active.erase l).erase r)) else none
    | _, _ => none
  else none

def mergePath {n : ℕ} (parent : Fin n → Option (Fin n)) (a : Config n)
    (path : List (Fin n × Fin n)) : Option (Config n) :=
  path.foldl (fun acc pair => acc.bind fun state => compatibleMerge parent state pair) (some a)

def pairDenominator (i j : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc (j + 1) i, ((k.choose 2 : ℕ) : ℝ)

def legalPaths {n : ℕ} (parent : Fin n → Option (Fin n)) (a b : Config n) : ℕ :=
  (Finset.univ.filter (fun path : Fin (a.card - b.card) → Fin n × Fin n =>
    mergePath parent a (List.ofFn path) = some b)).card

def configurationKernel {n : ℕ} (parent : Fin n → Option (Fin n))
    (counts : CountKernel) (a b : Config n) : ℝ :=
  if b.card ≤ a.card then
    counts a.card b.card * (legalPaths parent a b : ℝ) / pairDenominator a.card b.card
  else 0

/-- The independent uniform pair contribution along a specified list of legal merges. -/
def pathPairWeight : ℕ → ℕ → ℝ
  | _, 0 => 1
  | i, r + 1 => ((i.choose 2 : ℕ) : ℝ)⁻¹ * pathPairWeight (i - 1) r

theorem branch_configuration_probability {n : ℕ}
    (parent : Fin n → Option (Fin n)) (counts : CountKernel) (a b : Config n)
    (hsize : b.card ≤ a.card) :
    configurationKernel parent counts a b =
      ∑ path : Fin (a.card - b.card) → Fin n × Fin n,
        if mergePath parent a (List.ofFn path) = some b then
          counts a.card b.card * pathPairWeight a.card (a.card - b.card)
        else 0 := by
  sorry

/-- A population module after subdivision at species boundaries and origins
of new daughter loci. At a daughter origin the arriving lineage is its token. -/
inductive Population (n : ℕ) where
  | samples (inputs : Config n)
  | arrive (token : Fin n) (below : Population n)
  | join (left right : Population n)
  | branch (counts : CountKernel) (below : Population n)

def topologyTable {n : ℕ} (parent : Fin n → Option (Fin n)) :
    Population n → Config n → ℝ
  | .samples inputs, state => if state = inputs then 1 else 0
  | .arrive token below, state =>
      if token ∈ state then topologyTable parent below (state.erase token) else 0
  | .join left right, state =>
      ∑ ab : Config n × Config n,
        if Disjoint ab.1 ab.2 ∧ ab.1 ∪ ab.2 = state then
          topologyTable parent left ab.1 * topologyTable parent right ab.2
        else 0
  | .branch counts below, state =>
      ∑ input : Config n, topologyTable parent below input *
        configurationKernel parent counts input state

def countTable {n : ℕ} : Population n → ℕ → ℝ
  | .samples inputs, j => if inputs.card = j then 1 else 0
  | .arrive _ below, j => if j = 0 then 0 else countTable below (j - 1)
  | .join left right, j =>
      ∑ i ∈ Finset.range (j + 1), countTable left i * countTable right (j - i)
  | .branch counts below, j =>
      ∑ i ∈ Finset.range (n + 1), countTable below i * counts i j

/-- Weight of a contracted compatible gene tree in one locus module.
For a mother module with an infinite top branch the denominator is one. -/
def moduleWeight {n : ℕ} (parent : Fin n → Option (Fin n)) (root : Fin n)
    (pop : Population n) : ℝ :=
  topologyTable parent pop ({root} : Config n) / countTable pop 1

/-- With independent modules and a fixed cut-compatible target, the direct
conditional summation and multiplication of normalized weights agree. -/
theorem independent_module_normalization {m : ℕ}
    (numerator completion : Fin m → ℝ)
    (hnum : ∀ i, 0 ≤ numerator i ∧ numerator i ≤ completion i)
    (hcomplete : ∀ i, 0 < completion i) :
    (∏ i, numerator i) / (∏ i, completion i) =
      ∏ i, numerator i / completion i := by
  sorry

/-- A finite branch-map distribution is indexed by complete compatible
traces; the map projection can give one map many preimages. -/
theorem projected_traceback_law {Trace Mapping : Type*}
    [Fintype Trace] [DecidableEq Mapping] (traceWeight : Trace → ℝ)
    (project : Trace → Mapping) (output : Mapping)
    (hnonneg : ∀ t, 0 ≤ traceWeight t)
    (hpositive : 0 < ∑ t, traceWeight t) :
    (∑ t, if project t = output then traceWeight t / (∑ s, traceWeight s) else 0) =
      (∑ t, if project t = output then traceWeight t else 0) / (∑ s, traceWeight s) := by
  sorry

section Posterior

variable {History : Type*} [MeasurableSpace History]

def evidence (proposal : Measure History) (weight : History → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, weight x ∂proposal

def posterior (proposal : Measure History) (weight : History → ℝ≥0∞) : Measure History :=
  (evidence proposal weight)⁻¹ • proposal.withDensity weight

def acceptance (weight : History → ℝ≥0∞) (current candidate : History) : ℝ≥0∞ :=
  min 1 (weight candidate / weight current)

def step (proposal : Measure History) (weight : History → ℝ≥0∞)
    (current : History) : Measure History :=
  let moved := proposal.withDensity (acceptance weight current)
  moved + (1 - moved Set.univ) • Measure.dirac current

def after (proposal : Measure History) (weight : History → ℝ≥0∞) :
    ℕ → Measure History → Measure History
  | 0, initial => initial
  | k + 1, initial => (after proposal weight k initial).bind (step proposal weight)

def tv (left right : Measure History) : ℝ :=
  sSup {d : ℝ | ∃ s : Set History, MeasurableSet s ∧
    d = |(left s).toReal - (right s).toReal|}

/-- G is the fixed input topology. Its probability given the dated
locus history is the supplied measurable weight W, computed above. -/
theorem independence_metropolis [MeasurableSingletonClass History]
    (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1)
    (hevidence : 0 < evidence proposal weight) :
    (posterior proposal weight).bind (step proposal weight) = posterior proposal weight ∧
    (∀ h, 0 < weight h → evidence proposal weight • posterior proposal weight ≤
      step proposal weight h) ∧
    ∀ h k, 0 < weight h →
      tv (after proposal weight k (Measure.dirac h)) (posterior proposal weight) ≤
        (1 - (evidence proposal weight).toReal) ^ k := by
  sorry

theorem rejection_waiting_time (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1) (hevidence : 0 < evidence proposal weight) :
    (∑' k : ℕ, (1 - evidence proposal weight) ^ k) =
      (evidence proposal weight)⁻¹ ∧
    ∀ event : Set History, MeasurableSet event →
      (proposal.withDensity weight) event / evidence proposal weight =
        posterior proposal weight event := by
  sorry

/-- Conditional traceback, before projecting the dated locus history to R. -/
theorem traceback_posterior_law {Mapping : Type*} [MeasurableSpace Mapping]
    (proposal : Measure History) [IsProbabilityMeasure proposal]
    (weight : History → ℝ≥0∞) (hweight : Measurable weight)
    (hbounded : ∀ h, weight h ≤ 1) (hevidence : 0 < evidence proposal weight)
    (traceback : History → Measure Mapping)
    (htraceback : ∀ h, IsProbabilityMeasure (traceback h))
    (hjoint : Measurable (fun h => Measure.map (Prod.mk h) (traceback h)))
    (event : Set (History × Mapping)) (hevent : MeasurableSet event) :
    ((posterior proposal weight).bind
        (fun h => Measure.map (Prod.mk h) (traceback h))) event =
      (∫⁻ h, weight h * (traceback h) ((Prod.mk h) ⁻¹' event) ∂proposal) /
        evidence proposal weight := by
  sorry

end Posterior

theorem rare_copy_pattern (birth duration population wait : ℝ)
    (hbirth : 0 < birth) (hduration : 0 < duration) (hpop : 0 < population)
    (hwait : 0 ≤ wait ∧ wait ≤ duration) :
    let u := Real.exp (-wait / (2 * population))
    let w := 1 - u + u / 3
    0 < Real.exp (-2 * birth * duration) * (1 - Real.exp (-birth * duration)) ∧
      w = 1 - 2 * u / 3 ∧ (1 : ℝ) / 3 ≤ w := by
  sorry

end DLCoalPosteriorChallenge
