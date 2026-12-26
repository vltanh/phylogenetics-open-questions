import Mathlib

namespace QuartetAML

open scoped BigOperators
open Filter

abbrev Split := Fin 3
abbrev Edge := Fin 5
abbrev Pattern := Fin 8
abbrev Law := Pattern → ℝ
abbrev Rates := Edge → ℝ
abbrev Choice := Fin 7 → Bool × Bool

def trueSplit : Split := 0
def internal : Edge := 4
noncomputable def referenceRates : Rates := ![398/1000, 346/1000, 3/1000, 3/1000, 134/1000]

def changed (k : Split) (x : Pattern) (ancestors : Bool × Bool) (edge : Edge) : Bool :=
  if edge = internal then
    !(ancestors.1 == ancestors.2)
  else
    let y := if edge.val = 0 ∨ edge.val = k.val + 1 then ancestors.1 else ancestors.2
    !(x.val.testBit edge.val == y)

noncomputable def pureLaw (k : Split) (p : Rates) : Law :=
  fun x => ∑ a : Bool × Bool, ∏ e : Edge, if changed k x a e then p e else 1 - p e

def masks (k : Split) (a : Choice) (e : Edge) : ℕ :=
  ∑ i : Fin 7, if changed k ⟨i.val + 1, by omega⟩ (a i) e then 2 ^ i.val else 0

noncomputable def mass (mu : Law) (m : ℕ) : ℝ :=
  ∑ i : Fin 7, if m.testBit i.val then mu ⟨i.val + 1, by omega⟩ else 0

noncomputable def h (q : ℝ) : ℝ :=
  -q * Real.log q - (1 - q) * Real.log (1 - q)

noncomputable def clippedEntropy (q : ℝ) : ℝ :=
  h (min q (1/2))

noncomputable def clamped (interiorFloor pendantFloor : ℝ) (e : Edge) (q : ℝ) : ℝ :=
  max (if e = internal then interiorFloor else pendantFloor) (min q (1/2))

noncomputable def edgeCost (q p : ℝ) : WithTop ℝ :=
  if p = 0 ∧ 0 < q then ⊤ else
    ↑(-q * Real.log p - (1 - q) * Real.log (1 - p))

noncomputable def loss (mu : Law) (k : Split) (a : Choice) (p : Rates) : WithTop ℝ :=
  ∑ e : Edge, edgeCost (mass mu (masks k a e)) (p e)

def admissible (interiorFloor pendantFloor : ℝ) (p : Rates) : Prop :=
  ∀ e : Edge, (if e = internal then interiorFloor else pendantFloor) ≤ p e ∧ p e ≤ 1/2

noncomputable def optimal (mu : Law) (interiorFloor pendantFloor : ℝ)
    (k : Split) (a : Choice) (p : Rates) : Prop :=
  admissible interiorFloor pendantFloor p ∧
  ∀ (l : Split) (b : Choice) (r : Rates), admissible interiorFloor pendantFloor r →
    loss mu k a p ≤ loss mu l b r

noncomputable def allWrong (mu : Law) (interiorFloor pendantFloor minLength : ℝ) : Prop :=
  ∀ (k : Split) (a : Choice) (p : Rates), optimal mu interiorFloor pendantFloor k a p →
    k ≠ trueSplit ∧ minLength < p internal

noncomputable def allContracted (mu : Law) : Prop :=
  ∀ (k : Split) (a : Choice) (p : Rates), optimal mu 0 0 k a p → p internal = 0

def starLeft : Edge → ℕ := ![45, 30, 0, 120, 0]
def starRight : Edge → ℕ := ![85, 102, 120, 0, 0]
def wrongTwo : Edge → ℕ := ![45, 102, 0, 0, 120]
def wrongThree : Edge → ℕ := ![85, 30, 0, 0, 120]

def listed (k : Split) (m : Edge → ℕ) : Prop :=
  m = starLeft ∨ m = starRight ∨ (k = 1 ∧ m = wrongTwo) ∨ (k = 2 ∧ m = wrongThree)

noncomputable def entropyScore (mu : Law) (m : Edge → ℕ) : ℝ :=
  ∑ e : Edge, clippedEntropy (mass mu (m e))

noncomputable def referenceLaw : Law := pureLaw trueSplit referenceRates

noncomputable def contrasts (mu : Law) : ℝ × ℝ :=
  (mass mu 45 - mass mu 85, mass mu 30 - mass mu 102)

noncomputable def totalVariation (mu nu : Law) : ℝ :=
  (∑ s : Pattern, |mu s - nu s|) / 2

noncomputable def rateDistance (p : Rates) : ℝ :=
  ∑ e : Edge, |p e - referenceRates e|

noncomputable def empirical {n : ℕ} (observations : Fin n → Pattern) : Law :=
  fun x => (∑ i : Fin n, if observations i = x then (1 : ℝ) else 0) / (n : ℝ)

noncomputable def sampleProbability (mu : Law) (n : ℕ) (event : Law → Prop) : ℝ := by
  classical
  exact ∑ observation : Fin n → Pattern,
    if event (empirical observation) then ∏ i : Fin n, mu (observation i) else 0

noncomputable def wrongLimit (p : Rates) : ℝ :=
  1/2 - Real.arcsin ((1 - 2 * p 0) * (1 - 2 * p 1)) / Real.pi

end QuartetAML
