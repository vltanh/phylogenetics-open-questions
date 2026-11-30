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

def Small (X Y r : ℝ) : ℝ := X * Y ^ 3 * (6 - r) / 90
def Common (X Y r : ℝ) : ℝ := X / 3 - X * Y / 3 + Small X Y r
def Major (X Y r : ℝ) : ℝ :=
  1 - 2 * X / 3 - 2 * Y / 3 + X * Y / 3 + Small X Y r
def Low (X Y r : ℝ) : ℝ := X * Y / 6 - X * Y ^ 3 * (9 + r) / 90
def High (X Y r : ℝ) : ℝ := Low X Y r + Y * (1 - X) / 3
def Gap (X Y r : ℝ) : ℝ := X * Y ^ 3 * r / 18
def Signal (X Y r : ℝ) : ℝ := X * Y ^ 5 * r ^ 2

/-- The order is ADR Table 5, with zero-based indices in Lean. -/
def leftLaw (X Y r : ℝ) : Fin 15 → ℝ :=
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

def rightLaw (X Y r : ℝ) (i : Fin 15) : ℝ := leftLaw X Y r (rootSwap i)

def Valid (X Y r : ℝ) : Prop :=
  0 < X ∧ X ≤ 1 ∧ 0 < Y ∧ Y ≤ 1 ∧ 0 < r ∧ r ≤ 1

def Distribution {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def Affinity {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ i, Real.sqrt (p i) * Real.sqrt (q i)

def Deficit (X Y r : ℝ) : ℝ :=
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
def BayesError {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ i, min (p i) (q i)) / 2

/-- The symmetric likelihood-ratio test, randomized fairly at ties. -/
noncomputable def likelihoodTest {α : Type*} (p q : α → ℝ) (i : α) : ℝ :=
  if p i < q i then 1 else if q i < p i then 0 else 1 / 2

/-- A length-indexed full sequence of observations, retaining their order. -/
def Sample (α : Type*) : ℕ → Type _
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

-- END SHARED DEFINITIONS

end RootingSamples
