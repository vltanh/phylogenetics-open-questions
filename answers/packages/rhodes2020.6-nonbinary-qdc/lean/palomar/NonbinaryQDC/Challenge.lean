module

public import Mathlib

/-! Independent targets with deliberate proof placeholders. Definitions contain no placeholders. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace NonbinaryQDC

abbrev Quartet := Fin 3
abbrev Frequencies := Quartet → ℝ

/-- Population law of a hard quartet polytomy. -/
def starLaw : Frequencies := fun _ => 1 / 3

/-- MSC quartet law with correct resolution `r` and contrast `g = 1 - exp (-t)`. -/
def resolvedLaw (r : Quartet) (g : ℝ) : Frequencies :=
  fun i => if i = r then 1 / 3 + 2 * g / 3 else 1 / 3 - g / 3

def ProbabilityVector (p : Frequencies) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

/-- Closed coordinatewise error ball; no independence is implicit. -/
def Close (h p : Frequencies) (ε : ℝ) : Prop := ∀ i, |h i - p i| ≤ ε

/-- A coordinate is called only when its lower confidence endpoint exceeds one third. -/
def calls (h : Frequencies) (ε : ℝ) : Finset Quartet := by
  classical
  exact Finset.univ.filter (fun i => 1 / 3 + ε < h i)

def population (truth : Option Quartet) (g : ℝ) : Frequencies :=
  match truth with
  | none => starLaw
  | some r => resolvedLaw r g

def truthCalls (truth : Option Quartet) : Finset Quartet :=
  match truth with
  | none => ∅
  | some r => {r}

def truthTable {Q : Type*} (truth : Q → Option Quartet) : Q → Finset Quartet :=
  fun q => truthCalls (truth q)

def callTable {Q : Type*} (ε : Q → ℝ) (h : Q → Frequencies) : Q → Finset Quartet :=
  fun q => calls (h q) (ε q)

def midpoint (r : Quartet) (g : ℝ) : Frequencies :=
  fun i => (starLaw i + resolvedLaw r g i) / 2

/-- Uniform correctness over valid frequency vectors in the closed error ball. -/
def RobustAt (decide : Frequencies → Option Quartet) (p : Frequencies)
    (ε : ℝ) (answer : Option Quartet) : Prop :=
  ∀ h, ProbabilityVector h → Close h p ε → decide h = answer

/-- Finite weighted event mass. For probabilities additionally assume weights sum to one. -/
def eventMass {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if event ω then weight ω else 0

end NonbinaryQDC
end
-- END SHARED DEFINITIONS

noncomputable section
open scoped BigOperators
namespace NonbinaryQDCChallenge
open NonbinaryQDC

theorem star_probability : ProbabilityVector starLaw := by
  sorry

theorem resolved_probability (r : Quartet) {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    ProbabilityVector (resolvedLaw r g) := by
  sorry

theorem star_no_call {h : Frequencies} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : Close h starLaw ε) : calls h ε = ∅ := by
  sorry

theorem resolved_calls_sound {h : Frequencies} {r : Quartet} {g ε : ℝ}
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hc : Close h (resolvedLaw r g) ε) :
    calls h ε ⊆ {r} := by
  sorry

theorem resolved_exact_calls {h : Frequencies} {r : Quartet} {g ε : ℝ}
    (hε : 0 ≤ ε) (hgap : 3 * ε < g) (hc : Close h (resolvedLaw r g) ε) :
    calls h ε = {r} := by
  sorry

theorem model_calls_sound {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hc : Close h (population truth g) ε) :
    calls h ε ⊆ truthCalls truth := by
  sorry

theorem exact_calls {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hε : 0 ≤ ε) (hc : Close h (population truth g) ε)
    (hgap : ∀ r, truth = some r → 3 * ε < g) :
    calls h ε = truthCalls truth := by
  sorry

theorem family_calls_sound {Q : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies) (hgap : ∀ q, 0 ≤ gap q)
    (hε : ∀ q, 0 ≤ ε q) (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q)) :
    ∀ q, callTable ε h q ⊆ truthTable truth q := by
  sorry

theorem family_exact_calls {Q : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies) (hε : ∀ q, 0 ≤ ε q)
    (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q))
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q) :
    callTable ε h = truthTable truth := by
  sorry

theorem family_decoder_exact {Q Output : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies)
    (decode : (Q → Finset Quartet) → Output) (hε : ∀ q, 0 ≤ ε q)
    (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q))
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q) :
    decode (callTable ε h) = decode (truthTable truth) := by
  sorry

theorem midpoint_probability (r : Quartet) {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    ProbabilityVector (midpoint r g) := by
  sorry

theorem midpoint_indistinguishable (r : Quartet) {g : ℝ} (hg : 0 ≤ g) :
    Close (midpoint r g) starLaw (g / 3) ∧
      Close (midpoint r g) (resolvedLaw r g) (g / 3) := by
  sorry

theorem midpoint_coordinate_distances (r : Quartet) {g : ℝ} (hg : 0 ≤ g) :
    |midpoint r g r - starLaw r| = g / 3 ∧
      |midpoint r g r - resolvedLaw r g r| = g / 3 := by
  sorry

theorem no_robust_classifier (r : Quartet) {g ε : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (hε : g / 3 ≤ ε) :
    ¬ ∃ decide : Frequencies → Option Quartet,
      RobustAt decide starLaw ε none ∧ RobustAt decide (resolvedLaw r g) ε (some r) := by
  sorry

theorem eventMass_union_bound {Ω I : Type*} [Fintype Ω] [Fintype I]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (bad : I → Ω → Prop) :
    eventMass weight (fun ω => ∃ i, bad i ω) ≤ ∑ i, eventMass weight (bad i) := by
  sorry

theorem weighted_decoder_failure_bound {Ω Q Output : Type*} [Fintype Ω] [Fintype Q]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (truth : Q → Option Quartet) (gap ε : Q → ℝ)
    (observed : Ω → Q → Frequencies) (decode : (Q → Finset Quartet) → Output)
    (tail : Q → Quartet → ℝ) (hε : ∀ q, 0 ≤ ε q)
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q)
    (htail : ∀ q i, eventMass weight
      (fun ω => ε q < |observed ω q i - population (truth q) (gap q) i|) ≤ tail q i) :
    eventMass weight (fun ω => decode (callTable ε (observed ω)) ≠
      decode (truthTable truth)) ≤ ∑ q, ∑ i, tail q i := by
  sorry

theorem weighted_table_failure_bound {Ω Q : Type*} [Fintype Ω] [Fintype Q]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (truth : Q → Option Quartet) (gap ε : Q → ℝ) (observed : Ω → Q → Frequencies)
    (tail : Q → Quartet → ℝ) (hε : ∀ q, 0 ≤ ε q)
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q)
    (htail : ∀ q i, eventMass weight
      (fun ω => ε q < |observed ω q i - population (truth q) (gap q) i|) ≤ tail q i) :
    eventMass weight (fun ω => callTable ε (observed ω) ≠ truthTable truth) ≤
      ∑ q, ∑ i, tail q i := by
  sorry

theorem eventual_family_recovery {Q Output : Type*} [Fintype Q]
    (truth : Q → Option Quartet) (gap : Q → ℝ)
    (ε : ℕ → Q → ℝ) (observed : ℕ → Q → Frequencies)
    (decode : (Q → Finset Quartet) → Output) (hε : ∀ m q, 0 ≤ ε m q)
    (hc : ∀ q, ∃ N : ℕ, ∀ m, N ≤ m →
      Close (observed m q) (population (truth q) (gap q)) (ε m q))
    (hgap : ∀ q r, truth q = some r → ∃ N : ℕ, ∀ m, N ≤ m → 3 * ε m q < gap q) :
    ∃ N : ℕ, ∀ m, N ≤ m →
      callTable (ε m) (observed m) = truthTable truth ∧
      decode (callTable (ε m) (observed m)) = decode (truthTable truth) := by
  sorry

end NonbinaryQDCChallenge
end
