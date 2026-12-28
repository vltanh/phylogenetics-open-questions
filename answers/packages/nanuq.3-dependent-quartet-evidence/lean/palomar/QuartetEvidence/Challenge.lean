import Mathlib

noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace QuartetEvidence

/-- Finite expectation, with the law specified separately. -/
def avg {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x

/-- Probability mass of one quartet category in a whole-locus distribution. -/
def mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (label : Ω → Fin 3)
    (i : Fin 3) : ℝ := ∑ x, if label x = i then p x else 0

/-- The three possible equality axes of a concordance factor. -/
def first : Fin 3 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1
def second : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 2

/-- A pair-contrast bet; a zero bet also implements skipping a whole locus. -/
def multiplier (b : ℝ) (i j z : Fin 3) : ℝ :=
  1 + b * ((if z = i then 1 else 0) - (if z = j then 1 else 0))

/-- Uniform-beta predictive bet after `a` plus and `b` minus observations. -/
def betaBet (a b : ℕ) : ℝ := ((a : ℝ) - b) / (a + b + 2)

/-- Real factorial, used only to state the exact evidence value. -/
def rfact : ℕ → ℝ | 0 => 1 | n + 1 => (n + 1) * rfact n

/-- Uniform-beta likelihood ratio for two category counts. -/
def pairCapital (a b : ℕ) : ℝ :=
  (2 : ℝ) ^ (a + b) * rfact a * rfact b / rfact (a + b + 1)

/-- Counts from a predictably selected sequence of complete loci. -/
def pairCounts {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) : List Ω → ℕ × ℕ
  | [] => (0, 0)
  | x :: h =>
    let c := pairCounts label axis use h
    if use h then
      if label x = first axis then (c.1 + 1, c.2)
      else if label x = second axis then (c.1, c.2 + 1)
      else c
    else c

/-- The exact strategy used by the count implementation. -/
def betaStrategy {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) : ℝ :=
  if use h then betaBet (pairCounts label axis use h).1 (pairCounts label axis use h).2
  else 0

/-- All factors for an axis; `bet h` is chosen before seeing the next locus. -/
def factor {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (bet : List Ω → ℝ) (h : List Ω) (x : Ω) : ℝ :=
  multiplier (bet h) (first axis) (second axis) (label x)

/-- Multiplicative wealth, initialized at one. -/
def wealth {Ω : Type*} (f : List Ω → Ω → ℝ) : List Ω → ℝ
  | [] => 1
  | x :: h => wealth f h * f h x

/-- Evidence against the union of the three equality axes. -/
def cutEvidence {Ω : Type*} (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (h : List Ω) : ℝ :=
  min (wealth (factor label 0 (bet 0)) h)
    (min (wealth (factor label 1 (bet 1)) h)
      (wealth (factor label 2 (bet 2)) h))

/-- Exact finite expectation at a common stopping rule, with a forced horizon. -/
def stopped {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (stop : List Ω → Bool) (pay : List Ω → ℝ) : ℕ → List Ω → ℝ
  | 0, h => pay h
  | n + 1, h => if stop h then pay h else ∑ x, p h x * stopped p stop pay n (x :: h)

/-- Probability of hitting an event by the finite horizon. -/
def hitProb {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (event : List Ω → Bool) : ℕ → List Ω → ℝ
  | 0, h => if event h then 1 else 0
  | n + 1, h => if event h then 1 else ∑ x, p h x * hitProb p event n (x :: h)

/-- False discovery proportion, zero when the rejection set is empty. -/
def fdp {Q : Type*} [DecidableEq Q] (nulls rejected : Finset Q) : ℝ :=
  ((rejected ∩ nulls).card : ℝ) / max 1 (rejected.card : ℝ)

/-- The self-consistency inequality satisfied by e-BH rejections. -/
def SelfConsistent {Q : Type*} [DecidableEq Q] (m : ℕ) (α : ℝ)
    (e : Q → ℝ) (rejected : Finset Q) : Prop :=
  ∀ q ∈ rejected, (m : ℝ) ≤ α * rejected.card * e q

/-- Candidate e-BH threshold set at proposed rejection count `k`. -/
def thresholdSet {Q : Type*} [DecidableEq Q] (all : Finset Q)
    (α : ℝ) (e : Q → ℝ) (k : ℕ) : Finset Q := by
  classical
  exact all.filter (fun q => (all.card : ℝ) ≤ α * k * e q)

/-- The probability simplex for one quartet. -/
def ProbVector (p : Fin 3 → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The complete cut null, including all three axes and their common star. -/
def CutVector (p : Fin 3 → ℝ) : Prop := ∃ axis, p (first axis) = p (second axis)

/-- An equality axis valid conditionally on the entire past, at every history. -/
def AxisNull {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (label : Ω → Fin 3) (axis : Fin 3) : Prop :=
  ∀ h, mass (p h) label (first axis) = mass (p h) label (second axis)

end QuartetEvidence
-- END SHARED DEFINITIONS

namespace QuartetEvidenceChallenge
open QuartetEvidence

theorem multiplier_average {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (label : Ω → Fin 3) (b : ℝ) (i j : Fin 3) :
    avg p (fun x => multiplier b i j (label x)) =
      (∑ x, p x) + b * (mass p label i - mass p label j) := by
  sorry

theorem multiplier_nonneg (b : ℝ) (hb : -1 ≤ b ∧ b ≤ 1)
    (i j z : Fin 3) (hij : i ≠ j) : 0 ≤ multiplier b i j z := by
  sorry

theorem beta_bet_bounds (a b : ℕ) : -1 < betaBet a b ∧ betaBet a b < 1 := by
  sorry

theorem beta_predictive_factors (a b : ℕ) :
    1 + betaBet a b = 2 * (a + 1) / (a + b + 2) ∧
    1 - betaBet a b = 2 * (b + 1) / (a + b + 2) := by
  sorry

theorem pair_capital_zero : pairCapital 0 0 = 1 := by
  sorry

theorem pair_capital_left (a b : ℕ) :
    pairCapital (a + 1) b = pairCapital a b * (1 + betaBet a b) := by
  sorry

theorem pair_capital_right (a b : ℕ) :
    pairCapital a (b + 1) = pairCapital a b * (1 - betaBet a b) := by
  sorry

theorem beta_strategy_bounds {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) :
    -1 ≤ betaStrategy label axis use h ∧ betaStrategy label axis use h ≤ 1 := by
  sorry

theorem beta_wealth_counts {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) :
    wealth (factor label axis (betaStrategy label axis use)) h =
      pairCapital (pairCounts label axis use h).1 (pairCounts label axis use h).2 := by
  sorry

theorem stopped_capital_le {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (stop : List Ω → Bool) (w : List Ω → ℝ)
    (hstep : ∀ h, (∑ x, p h x * w (x :: h)) ≤ w h)
    (n : ℕ) (h : List Ω) : stopped p stop w n h ≤ w h := by
  sorry

theorem axis_step {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hs : ∀ h, ∑ x, p h x = 1) (label : Ω → Fin 3)
    (axis : Fin 3) (bet : List Ω → ℝ) (hn : AxisNull p label axis)
    (h : List Ω) :
    (∑ x, p h x * wealth (factor label axis bet) (x :: h)) =
      wealth (factor label axis bet) h := by
  sorry

theorem cut_nonneg {Ω : Type*} (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (hb : ∀ axis h, -1 ≤ bet axis h ∧ bet axis h ≤ 1)
    (h : List Ω) : 0 ≤ cutEvidence label bet h := by
  sorry

theorem stopped_cut_evalue {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (stop : List Ω → Bool) (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (hn : ∃ axis, AxisNull p label axis)
    (n : ℕ) : stopped p stop (cutEvidence label bet) n [] ≤ 1 := by
  sorry

theorem hit_capital_bound {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (event : List Ω → Bool) (w : List Ω → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hstep : ∀ h, ∑ x, p h x * w (x :: h) ≤ w h)
    (c : ℝ) (hc : 0 ≤ c) (hcross : ∀ h, event h = true → 1 ≤ c * w h)
    (n : ℕ) (h : List Ω) : hitProb p event n h ≤ c * w h := by
  sorry

theorem cut_crossing_bound {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (label : Ω → Fin 3) (bet : Fin 3 → List Ω → ℝ)
    (hb : ∀ axis h, -1 ≤ bet axis h ∧ bet axis h ≤ 1)
    (hn : ∃ axis, AxisNull p label axis) (δ : ℝ) (hδ : 0 ≤ δ)
    (event : List Ω → Bool) (hevent : ∀ h, event h = true → 1 ≤ δ * cutEvidence label bet h)
    (n : ℕ) : hitProb p event n [] ≤ δ := by
  sorry

theorem familywise_crossing_bound {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (nulls : Finset Q)
    (label : Q → Ω → Fin 3) (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (δ : Q → ℝ) (hδ : ∀ q ∈ nulls, 0 ≤ δ q)
    (event : List Ω → Bool)
    (hevent : ∀ h, event h = true →
      ∃ q ∈ nulls, 1 ≤ δ q * cutEvidence (label q) (bet q) h)
    (n : ℕ) : hitProb p event n [] ≤ ∑ q ∈ nulls, δ q := by
  sorry

theorem fdp_bound {Q : Type*} [DecidableEq Q] (nulls rejected : Finset Q)
    (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (e : Q → ℝ) (he : ∀ q ∈ nulls, 0 ≤ e q)
    (hsc : SelfConsistent m α e rejected) :
    fdp nulls rejected ≤ α / m * ∑ q ∈ nulls, e q := by
  sorry

theorem threshold_selfconsistent {Q : Type*} [DecidableEq Q]
    (all : Finset Q) (α : ℝ) (hα : 0 ≤ α) (e : Q → ℝ)
    (he : ∀ q ∈ all, 0 ≤ e q) (k : ℕ)
    (hk : k ≤ (thresholdSet all α e k).card) :
    SelfConsistent all.card α e (thresholdSet all α e k) := by
  sorry

theorem stopped_fdr {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (stop : List Ω → Bool)
    (nulls : Finset Q) (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (label : Q → Ω → Fin 3) (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (rejected : List Ω → Finset Q)
    (hsc : ∀ h, SelfConsistent m α (fun q => cutEvidence (label q) (bet q) h) (rejected h))
    (n : ℕ) :
    stopped p stop (fun h => fdp nulls (rejected h)) n [] ≤ α * nulls.card / m := by
  sorry

theorem stopped_fdr_level {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (stop : List Ω → Bool)
    (nulls : Finset Q) (m : ℕ) (hm : 0 < m) (hcard : nulls.card ≤ m)
    (α : ℝ) (hα : 0 ≤ α) (label : Q → Ω → Fin 3)
    (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (rejected : List Ω → Finset Q)
    (hsc : ∀ h, SelfConsistent m α (fun q => cutEvidence (label q) (bet q) h) (rejected h))
    (n : ℕ) : stopped p stop (fun h => fdp nulls (rejected h)) n [] ≤ α := by
  sorry

theorem universal_one_locus_iff (g : Fin 3 → ℝ) :
    (∀ p : Fin 3 → ℝ, ProbVector p → CutVector p → ∑ i, p i * g i ≤ 1) ↔
      ∀ i, g i ≤ 1 := by
  sorry

theorem current_locus_selection_bias (b : ℝ) (hb : 0 < b) :
    (1 / 2 : ℝ) * (1 + b) + (1 / 2 : ℝ) * 1 = 1 + b / 2 ∧
    1 < (1 / 2 : ℝ) * (1 + b) + (1 / 2 : ℝ) * 1 := by
  sorry

end QuartetEvidenceChallenge
