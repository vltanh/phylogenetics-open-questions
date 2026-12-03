module

public import Mathlib

@[expose] public section

namespace MRPPhase

open scoped BigOperators
open Filter

abbrev Leaves (m : ℕ) := Finset (Fin m)
abbrev Splits (m : ℕ) := Finset (Leaves m)

def allLeaves (m : ℕ) : Leaves m := Finset.univ

/-- Orient a split away from the greatest leaf of its source set. -/
def oriented {m : ℕ} (Y A : Leaves m) : Prop :=
  ∀ a ∈ A, ∃ b ∈ Y, a < b

def validSplit {m : ℕ} (Y A : Leaves m) : Prop :=
  A ⊆ Y ∧ 2 ≤ A.card ∧ 2 ≤ (Y \ A).card ∧ oriented Y A

def validTree {m : ℕ} (Y : Leaves m) (C : Splits m) : Prop :=
  (∀ A ∈ C, validSplit Y A) ∧
  (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧ C.card = Y.card - 3

abbrev Tree {m : ℕ} (Y : Leaves m) := {C : Splits m // validTree Y C}

noncomputable instance {m : ℕ} (Y : Leaves m) : Fintype (Tree Y) := by
  classical
  exact Fintype.ofFinite _

noncomputable def orient {m : ℕ} (Y A : Leaves m) : Leaves m := by
  classical
  exact if oriented Y A then A else Y \ A

noncomputable def restrict {m : ℕ} (Y : Leaves m) (C : Splits m) : Splits m := by
  classical
  exact (C.image (fun A => orient Y (A ∩ Y))).filter (validSplit Y)

def vertices {m : ℕ} (Y : Leaves m) (C : Splits m) : Splits m :=
  insert Y (C ∪ Y.image (fun a => {a}))

def properSubset {m : ℕ} (A B : Leaves m) : Prop := A ⊆ B ∧ A ≠ B

def childParent {m : ℕ} (V : Splits m) (A B : Leaves m) : Prop :=
  properSubset A B ∧ ¬ ∃ C ∈ V, properSubset A C ∧ properSubset C B

noncomputable def changes {m : ℕ} (V : Splits m) (h : Leaves m → Bool) : ℕ := by
  classical
  exact ∑ A ∈ V, ∑ B ∈ V, if childParent V A B ∧ h A ≠ h B then 1 else 0

noncomputable def parsimony {m : ℕ} (Y : Leaves m) (C : Splits m) (split : Leaves m) : ℕ :=
  sInf {cost | ∃ h : Leaves m → Bool,
    (∀ a ∈ Y, h {a} = decide (a ∈ split)) ∧ changes (vertices Y C) h = cost}

noncomputable def loss {m : ℕ} (Y : Leaves m) (input candidate : Splits m) : ℕ :=
  ∑ A ∈ input, parsimony Y candidate A

structure ErrorSchedule (m : ℕ) where
  sites : ℕ → Leaves m
  beta : ℕ → ℝ
  distance : Leaves m → Splits m → Splits m → ℝ

def ErrorSchedule.admissible {m : ℕ} (s : ErrorSchedule m) : Prop :=
  (∀ i, 0 ≤ s.beta i) ∧ (∀ Y A B, 0 ≤ s.distance Y A B) ∧
  (∀ Y A, s.distance Y A A = 0)

abbrev Candidate (m : ℕ) := Tree (allLeaves m)

noncomputable def weight {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (i : ℕ) (U : Tree (s.sites i)) : ℝ :=
  Real.exp (-s.beta i * s.distance (s.sites i) U.val (restrict (s.sites i) truth.val))

noncomputable def sourceProbability {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (i : ℕ) (U : Tree (s.sites i)) : ℝ :=
  weight s truth i U / (∑ V : Tree (s.sites i), weight s truth i V)

noncomputable def contrast {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (i : ℕ) (U : Tree (s.sites i)) : ℝ :=
  let Y := s.sites i
  (loss Y U.val (restrict Y rival.val) : ℝ) - (loss Y U.val (restrict Y truth.val) : ℝ)

noncomputable def mean {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (i : ℕ) : ℝ :=
  ∑ U : Tree (s.sites i), sourceProbability s truth i U * contrast s truth rival i U

noncomputable def cumMean {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, mean s truth rival i

noncomputable def cumVar {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ U : Tree (s.sites i),
    sourceProbability s truth i U * (contrast s truth rival i U - mean s truth rival i)^2

abbrev Samples {m : ℕ} (s : ErrorSchedule m) (n : ℕ) := ∀ i : Fin n, Tree (s.sites i.val)

noncomputable def profileMass {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (inputs : Samples s n) : ℝ :=
  ∏ i : Fin n, sourceProbability s truth i.val (inputs i)

noncomputable def profileGap {m n : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (inputs : Samples s n) : ℝ :=
  ∑ i : Fin n, contrast s truth rival i.val (inputs i)

noncomputable def pairWin {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (n : ℕ) : ℝ := by
  classical
  exact ∑ inputs : Samples s n,
    if 0 < profileGap s truth rival inputs then profileMass s truth inputs else 0

noncomputable def pairTie {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (n : ℕ) : ℝ := by
  classical
  exact ∑ inputs : Samples s n,
    if profileGap s truth rival inputs = 0 then profileMass s truth inputs else 0

noncomputable def optProbability {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (strict : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ inputs : Samples s n,
    if (∀ rival : Candidate m, rival ≠ truth →
      if strict then 0 < profileGap s truth rival inputs else 0 ≤ profileGap s truth rival inputs)
    then profileMass s truth inputs else 0

def consistent {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m) : Prop :=
  Tendsto (optProbability s truth true) atTop (𝓝 1)

noncomputable def gaussianCDF (a : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Iic a, Real.exp (-(x^2) / 2)

noncomputable def rfConsensus (m : ℕ) (beta : ℕ → ℝ) : ErrorSchedule m where
  sites := fun _ => allLeaves m
  beta := beta
  distance := fun _ A B => ((A \ B).card + (B \ A).card : ℕ)

noncomputable def refCount {m : ℕ} (Y : Leaves m) (S : Splits m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun U : Tree Y => S ⊆ U.val)).card

noncomputable def splitWeight {m : ℕ} (Y : Leaves m) (truth : Tree Y) (S : Splits m) (q : ℝ) : ℝ :=
  ∑ B ∈ truth.val.powerset, (q-1)^B.card * (refCount Y (B ∪ S) : ℝ)

noncomputable def mask (m k : ℕ) : Leaves m :=
  Finset.univ.filter (fun i => k.testBit i.val)

noncomputable def sixShape (truth : Candidate 6) (codes : List ℕ) : Prop :=
  ∃ π : Fin 6 ≃ Fin 6,
    truth.val = codes.toFinset.image
      (fun k => orient (allLeaves 6) ((mask 6 k).image π))

noncomputable def caterpillar (truth : Candidate 6) : Prop := sixShape truth [17, 25, 29]
noncomputable def threeCherry (truth : Candidate 6) : Prop := sixShape truth [12, 17, 29]

def phasePolynomial (q : ℝ) : ℝ := q^3 + 3*q^2 - 10

def caterpillarNormalizer (q : ℝ) : ℝ := 74 + 24*q + 6*q^2 + q^3

def caterpillarSecond (q : ℝ) : ℝ := 10 + 8*q + 5*q^2 + q^3

noncomputable def criticalQ : ℝ := sInf {q : ℝ | 1 < q ∧ phasePolynomial q = 0}
noncomputable def criticalBeta : ℝ := Real.log criticalQ / 2

end MRPPhase

namespace MRPPhaseChallenge

open MRPPhase Filter
open scoped BigOperators

/-- Theorem 1, exact consistency for the independent exponential prefix law. -/
theorem consistency_criterion {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (hs : s.admissible) :
    consistent s truth ↔ ∀ rival : Candidate m, rival ≠ truth →
      Tendsto (fun n => cumMean s truth rival n / (1 + Real.sqrt (cumVar s truth rival n))) atTop atTop := by
  sorry

/-- Theorem 1, pairwise Gaussian approximation with moving mean and vanishing ties. -/
theorem divergent_variance {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (hs : s.admissible) (hv : Tendsto (cumVar s truth rival) atTop atTop) :
    Tendsto (fun n => pairWin s truth rival n -
      gaussianCDF (cumMean s truth rival n / Real.sqrt (cumVar s truth rival n))) atTop (𝓝 0) ∧
    Tendsto (pairTie s truth rival) atTop (𝓝 0) := by
  sorry

/-- Section 2, RF weights of trees containing prescribed splits. -/
theorem refinement_weight {m : ℕ} (Y : Leaves m) (truth : Tree Y) (S : Splits m) (q : ℝ) :
    splitWeight Y truth S q =
      ∑ U : Tree Y, if S ⊆ U.val then q^(U.val ∩ truth.val).card else 0 := by
  sorry

/-- Theorem 2, unconditional positive fixed-parameter regions on the small shapes. -/
theorem small_fixed_parameter {m : ℕ} (truth : Candidate m) (beta : ℝ)
    (hb : 0 < beta) (hm : m = 4 ∨ m = 5) : consistent (rfConsensus m (fun _ => beta)) truth := by
  sorry

/-- Theorem 2, three-cherry fixed-parameter consistency. -/
theorem three_cherry_fixed (truth : Candidate 6) (ht : threeCherry truth) (beta : ℝ)
    (hb : 0 < beta) : consistent (rfConsensus 6 (fun _ => beta)) truth := by
  sorry

/-- Theorem 2, the three sharp regimes for the six-taxon caterpillar. -/
theorem caterpillar_fixed (truth : Candidate 6) (ht : caterpillar truth) (beta : ℝ)
    (hb : 0 ≤ beta) :
    (1 < criticalQ ∧ phasePolynomial criticalQ = 0 ∧
      ∀ q : ℝ, 1 < q → phasePolynomial q = 0 → q = criticalQ) ∧
    (beta < criticalBeta → Tendsto (optProbability (rfConsensus 6 (fun _ => beta)) truth false)
      atTop (𝓝 0)) ∧
    (beta = criticalBeta → ∀ strict : Bool,
      Tendsto (optProbability (rfConsensus 6 (fun _ => beta)) truth strict) atTop (𝓝 (1/2))) ∧
    (criticalBeta < beta → consistent (rfConsensus 6 (fun _ => beta)) truth) := by
  sorry

/-- Corollary 3, a single explicit criterion for six-taxon caterpillar consensus. -/
theorem caterpillar_schedule (truth : Candidate 6) (ht : caterpillar truth) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) :
    consistent (rfConsensus 6 beta) truth ↔
      Tendsto (fun n =>
        (∑ i ∈ Finset.range n,
          phasePolynomial (Real.exp (2*beta i)) / caterpillarNormalizer (Real.exp (2*beta i))) /
        (1 + Real.sqrt (∑ i ∈ Finset.range n, (Real.exp (2*beta i))⁻¹))) atTop atTop := by
  sorry

/-- Corollary 3, vanishing-signal criterion on the remaining small shapes. -/
theorem small_schedule {m : ℕ} (truth : Candidate m) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) (hm : m = 4 ∨ m = 5) :
    consistent (rfConsensus m beta) truth ↔
      Tendsto (fun n => (∑ i ∈ Finset.range n, min (beta i) 1) / Real.sqrt n) atTop atTop := by
  sorry

/-- Corollary 3, the same vanishing-signal criterion on the three-cherry shape. -/
theorem three_cherry_schedule (truth : Candidate 6) (ht : threeCherry truth) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) :
    consistent (rfConsensus 6 beta) truth ↔
      Tendsto (fun n => (∑ i ∈ Finset.range n, min (beta i) 1) / Real.sqrt n) atTop atTop := by
  sorry

end MRPPhaseChallenge
