import Mathlib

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

open scoped BigOperators
open RootingSamples

namespace RootingSamplesChallenge

variable {α : Type*} [Fintype α]

theorem cell_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 ≤ Small X Y r ∧ 0 ≤ Common X Y r ∧ 0 ≤ Major X Y r ∧
    X * Y / 18 ≤ Low X Y r ∧ Low X Y r ≤ High X Y r ∧
    0 ≤ Gap X Y r ∧ Low X Y r + Gap X Y r ≤ X * Y / 6 := by
  sorry

theorem left_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (leftLaw X Y r) := by
  sorry

theorem right_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (rightLaw X Y r) := by
  sorry

theorem signal_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 < Signal X Y r ∧ Signal X Y r ≤ 1 := by
  sorry

theorem gap_signal_identity (X Y r : ℝ) :
    324 * Gap X Y r ^ 2 = X * Y * Signal X Y r := by
  sorry

theorem exact_affinity {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (leftLaw X Y r) (rightLaw X Y r) = 1 - Deficit X Y r := by
  sorry

theorem deficit_bounds {X Y r : ℝ} (h : Valid X Y r) :
    Signal X Y r / 108 ≤ Deficit X Y r ∧
    Deficit X Y r ≤ Signal X Y r / 24 := by
  sorry

theorem affinity_bounds {X Y r : ℝ} (h : Valid X Y r) :
    1 - Signal X Y r / 24 ≤ Affinity (leftLaw X Y r) (rightLaw X Y r) ∧
    Affinity (leftLaw X Y r) (rightLaw X Y r) ≤ 1 - Signal X Y r / 108 := by
  sorry

theorem sample_distribution {p : α → ℝ} (hp : Distribution p) (n : ℕ) :
    Distribution (sampleLaw p n) := by
  sorry

theorem sample_affinity {p q : α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∀ n : ℕ, Affinity (sampleLaw p n) (sampleLaw q n) = Affinity p q ^ n := by
  sorry

theorem sample_all_tests_lower {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (n : ℕ)
    (t : Sample α n → ℝ) (ht : Test t) :
    Affinity p q ^ (2 * n) / 4 ≤ WorstError (sampleLaw p n) (sampleLaw q n) t := by
  sorry

theorem sample_likelihood_bounds {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hex : ∀ i, q i = p (e i)) (n : ℕ) :
    Affinity p q ^ (2 * n) / 4 ≤
      WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ∧
    WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ≤ Affinity p q ^ n / 2 := by
  sorry

theorem symmetric_likelihood_minimax {p q : α → ℝ} (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hq : ∀ i, q i = p (e i)) :
    WorstError p q (likelihoodTest p q) = BayesError p q := by
  sorry

theorem root_sample_lower {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Signal X Y r / 24) ^ (2 * m) / 4 ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  sorry

theorem root_sample_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  sorry

theorem root_likelihood_minimax {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  sorry

theorem branch_parameters_valid {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Valid (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) := by
  sorry

theorem signal_in_branch_lengths (x y z : ℝ) :
    Signal (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) =
      Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 := by
  sorry

theorem positive_branch_lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 24) ^ (2 * m) / 4 ≤
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m) t := by
  sorry

theorem positive_branch_upper {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) :
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (likelihoodTest
        (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
        (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)) ≤
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 108) ^ m / 2 := by
  sorry

theorem negative_log_bounds {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u / (1 - u) := by
  sorry

theorem necessary_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t)
    (herr : WorstError (sampleLaw (leftLaw X Y r) m)
      (sampleLaw (rightLaw X Y r) m) t ≤ η) :
    Real.log (1 / (4 * η)) / (-2 * Real.log (1 - Signal X Y r / 24)) ≤ (m : ℝ) := by
  sorry

theorem sufficient_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ)
    (hm : Real.log (1 / (2 * η)) / (-Real.log (1 - Signal X Y r / 108)) ≤ (m : ℝ)) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤ η := by
  sorry

end RootingSamplesChallenge
