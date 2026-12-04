import Mathlib

/-! # Definitions for the paired-root sample-complexity experiment

`leftLaw` is the published 15-cell unrooted-quintet MSC law, rewritten using
`X = exp (-x)`, `Y = exp (-y)`, and `r = 1 - exp (-6*z)`.
`rightLaw` interchanges the terminal species `d,e`.
The stochastic derivation of the table is credited to Allman--Degnan--Rhodes
(2011), Appendix B.2; it is not an axiom of the formal development.
All new results below concern these explicit finite probability laws.
-/

open scoped BigOperators

namespace RootingSamples

-- BEGIN SHARED DEFINITIONS

universe u

noncomputable def Small (X Y r : ℝ) : ℝ := X * Y ^ 3 * (6 - r) / 90
noncomputable def Common (X Y r : ℝ) : ℝ := X / 3 - X * Y / 3 + Small X Y r
noncomputable def Major (X Y r : ℝ) : ℝ :=
  1 - 2 * X / 3 - 2 * Y / 3 + X * Y / 3 + Small X Y r
noncomputable def Low (X Y r : ℝ) : ℝ := X * Y / 6 - X * Y ^ 3 * (9 + r) / 90
noncomputable def High (X Y r : ℝ) : ℝ := Low X Y r + Y * (1 - X) / 3
noncomputable def Gap (X Y r : ℝ) : ℝ := X * Y ^ 3 * r / 18
def Signal (X Y r : ℝ) : ℝ := X * Y ^ 5 * r ^ 2

/-- The order is ADR Table 5, with zero-based indices in Lean. -/
noncomputable def leftLaw (X Y r : ℝ) : Fin 15 → ℝ :=
  ![Major X Y r, High X Y r, High X Y r + Gap X Y r,
    Common X Y r, Low X Y r, Low X Y r + Gap X Y r,
    Small X Y r, Small X Y r, Low X Y r + Gap X Y r,
    Small X Y r, Small X Y r, Low X Y r, Common X Y r,
    Small X Y r, Small X Y r]

/-- Literal action of exchanging labels `d,e` on all fifteen unrooted trees. -/
def rootSwap : Fin 15 ≃ Fin 15 where
  toFun := ![0, 2, 1, 3, 5, 4, 9, 10, 11, 6, 7, 8, 12, 14, 13]
  invFun := ![0, 2, 1, 3, 5, 4, 9, 10, 11, 6, 7, 8, 12, 14, 13]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

noncomputable def rightLaw (X Y r : ℝ) (i : Fin 15) : ℝ := leftLaw X Y r (rootSwap i)

def Valid (X Y r : ℝ) : Prop :=
  0 < X ∧ X ≤ 1 ∧ 0 < Y ∧ Y ≤ 1 ∧ 0 < r ∧ r ≤ 1

def Distribution {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

noncomputable def Affinity {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ i, Real.sqrt (p i) * Real.sqrt (q i)

noncomputable def Deficit (X Y r : ℝ) : ℝ :=
  (Real.sqrt (High X Y r + Gap X Y r) - Real.sqrt (High X Y r)) ^ 2 +
  2 * (Real.sqrt (Low X Y r + Gap X Y r) - Real.sqrt (Low X Y r)) ^ 2

def Test {α : Type*} (t : α → ℝ) : Prop := ∀ i, 0 ≤ t i ∧ t i ≤ 1

/-- Probability of choosing the right root under the left law. -/
def LeftError {α : Type*} [Fintype α] (p t : α → ℝ) : ℝ := ∑ i, p i * t i
/-- Probability of choosing the left root under the right law. -/
def RightError {α : Type*} [Fintype α] (q t : α → ℝ) : ℝ :=
  ∑ i, q i * (1 - t i)
def WorstError {α : Type*} [Fintype α] (p q t : α → ℝ) : ℝ :=
  max (LeftError p t) (RightError q t)
noncomputable def BayesError {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ i, min (p i) (q i)) / 2

/-- The symmetric likelihood-ratio test, randomized fairly at ties. -/
noncomputable def likelihoodTest {α : Type*} (p q : α → ℝ) (i : α) : ℝ :=
  if p i < q i then 1 else if q i < p i then 0 else 1 / 2

/-- A length-indexed full sequence of observations, retaining their order. -/
def Sample (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => α × Sample α n

instance sampleFintype {α : Type*} [Fintype α] : (n : ℕ) → Fintype (Sample α n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI : Fintype (Sample α n) := sampleFintype n
    inferInstanceAs (Fintype (α × Sample α n))

def sampleLaw {α : Type*} (p : α → ℝ) : (n : ℕ) → Sample α n → ℝ
  | 0, _ => 1
  | n + 1, s => p s.1 * sampleLaw p n s.2

def sampleSwap {α : Type*} (e : α ≃ α) : (n : ℕ) → Sample α n ≃ Sample α n
  | 0 => Equiv.refl _
  | n + 1 => Equiv.prodCongr e (sampleSwap e n)

/-- A common finite observation channel, with a probability row for every input. -/
def Channel {α β : Type*} [Fintype β] (K : α → β → ℝ) : Prop :=
  ∀ a, Distribution (K a)

def channelLaw {α β : Type*} [Fintype α] (p : α → ℝ) (K : α → β → ℝ)
    (b : β) : ℝ := ∑ a, p a * K a b

/-- The exceptional event may have entirely different conditional laws at the two roots. -/
def contaminated {β : Type*} (q : ℝ) (good bad : β → ℝ) (b : β) : ℝ :=
  (1 - q) * good b + q * bad b

/-- Deterministic restriction of an expanded observation to a core observation. -/
noncomputable def marginal {α β : Type*} [Fintype β] (π : β → α)
    (u : β → ℝ) (a : α) : ℝ := by
  classical
  exact ∑ b, if π b = a then u b else 0

def sampleMap {α β : Type*} (π : β → α) : (n : ℕ) → Sample β n → Sample α n
  | 0, _ => PUnit.unit
  | n + 1, w => (π w.1, sampleMap π n w.2)

def ternaryLaw (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

/-- Plus: ADR cells 6 and 9; minus: cells 5 and 12; neutral: every other cell. -/
def signProjection : Fin 15 → Fin 3 := ![2, 2, 2, 2, 1, 0, 2, 2, 0, 2, 2, 1, 2, 2, 2]

noncomputable def signedLeft (X Y r : ℝ) : Fin 3 → ℝ :=
  ternaryLaw (2 * (Low X Y r + Gap X Y r)) (2 * Low X Y r)
    (1 - 4 * Low X Y r - 2 * Gap X Y r)

noncomputable def signedRight (X Y r : ℝ) : Fin 3 → ℝ :=
  ternaryLaw (2 * Low X Y r) (2 * (Low X Y r + Gap X Y r))
    (1 - 4 * Low X Y r - 2 * Gap X Y r)

def signedSwap : Fin 3 ≃ Fin 3 where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def signedValue : Fin 3 → ℝ := ![1, -1, 0]

def netScore : (m : ℕ) → Sample (Fin 3) m → ℝ
  | 0, _ => 0
  | m + 1, w => signedValue w.1 + netScore m w.2

/-- This test uses only counts; there are no branch parameters in its definition. -/
noncomputable def signTest (m : ℕ) (w : Sample (Fin 3) m) : ℝ :=
  if netScore m w < 0 then 1 else if 0 < netScore m w then 0 else 1 / 2

open MeasureTheory

/-- Rate of the first merger when there are `n + 3` lineages. -/
noncomputable def CollapseRate (n : ℕ) : ℝ := ((n : ℝ) + 3) * ((n : ℝ) + 2) / 2

/-- The exponential-tail coefficient for `n + 2` entering lineages. -/
noncomputable def CollapseCoeff (n : ℕ) : ℝ := 3 * ((n : ℝ) + 1) / ((n : ℝ) + 3)

/-- Exact first-holding-time input for the Kingman survival probabilities.
No collapse bound or statistical conclusion is included in these hypotheses. -/
structure CollapseRecurrence (f : ℕ → ℝ → ℝ) : Prop where
  continuous : ∀ n, Continuous (f n)
  base : ∀ t, 0 ≤ t → f 0 t = Real.exp (-t)
  step : ∀ n t, 0 ≤ t →
    f (n + 1) t = Real.exp (-(CollapseRate n * t)) +
      ∫ s in 0..t, CollapseRate n * Real.exp (-(CollapseRate n * s)) * f n (t - s)

/-- A clade with at most one entering lineage has already collapsed. -/
def enteringTail (f : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if k ≤ 1 then 0 else f (k - 2) t

-- END SHARED DEFINITIONS

end RootingSamples
