import Mathlib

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

open scoped BigOperators
open RootingSamples

namespace RootingSamplesChallenge

variable {α β : Type*} [Fintype α] [Fintype β]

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

theorem channel_distribution {p : α → ℝ} {K : α → β → ℝ}
    (hp : Distribution p) (hK : Channel K) : Distribution (channelLaw p K) := by
  sorry

theorem contaminated_distribution {u v : β → ℝ} {q : ℝ}
    (hu : Distribution u) (hv : Distribution v) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Distribution (contaminated q u v) := by
  sorry

theorem channel_affinity {p q : α → ℝ} {K : α → β → ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K) :
    Affinity p q ≤ Affinity (channelLaw p K) (channelLaw q K) := by
  sorry

theorem contaminated_channel_affinity {p q : α → ℝ} {K : α → β → ℝ}
    {b₀ b₁ : β → ℝ} {δ : ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * Affinity p q ≤
      Affinity (contaminated δ (channelLaw p K) b₀)
        (contaminated δ (channelLaw q K) b₁) := by
  sorry

theorem channel_sample_lower {p q : α → ℝ} {K : α → β → ℝ}
    {b₀ b₁ : β → ℝ} {δ : ℝ}
    (hp : Distribution p) (hq : Distribution q) (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    ((1 - δ) * Affinity p q) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw p K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw q K) b₁) m) test := by
  sorry

theorem marginal_expectation (π : β → α) (u : β → ℝ) (f : α → ℝ) :
    (∑ b, u b * f (π b)) = ∑ a, marginal π u a * f a := by
  sorry

theorem sample_marginal_expectation (π : β → α) {u : β → ℝ} {p : α → ℝ}
    (hπ : ∀ a, marginal π u a = p a) :
    ∀ (m : ℕ) (f : Sample α m → ℝ),
      (∑ w, sampleLaw u m w * f (sampleMap π m w)) =
        ∑ v, sampleLaw p m v * f v := by
  sorry

theorem sample_risk_lift (π : β → α) {u v : β → ℝ} {p q : α → ℝ}
    (hπp : ∀ a, marginal π u a = p a) (hπq : ∀ a, marginal π v a = q a)
    (m : ℕ) (test : Sample α m → ℝ) :
    WorstError (sampleLaw u m) (sampleLaw v m) (fun w => test (sampleMap π m w)) =
      WorstError (sampleLaw p m) (sampleLaw q m) test := by
  sorry

theorem expanded_root_lower {X Y r δ : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    ((1 - δ) * (1 - Signal X Y r / 24)) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  sorry

theorem expanded_budget_lower {X Y r δ : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁)
    (hδ : 0 ≤ δ) (hbudget : δ ≤ Signal X Y r / 24)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  sorry

theorem expanded_restriction_upper {X Y r : ℝ} (h : Valid X Y r)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => likelihoodTest (sampleLaw (leftLaw X Y r) m)
        (sampleLaw (rightLaw X Y r) m) (sampleMap π m w)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  sorry

theorem collapseCoeff_bounds (n : ℕ) : 1 ≤ CollapseCoeff n ∧ CollapseCoeff n < 3 := by
  sorry

theorem collapseCoeff_mono {n m : ℕ} (hnm : n ≤ m) :
    CollapseCoeff n ≤ CollapseCoeff m := by
  sorry

theorem collapseCoeff_rec (n : ℕ) :
    (CollapseRate n - 1) * CollapseCoeff (n + 1) = CollapseRate n * CollapseCoeff n := by
  sorry

theorem collapseCoeff_product (n : ℕ) :
    (∏ i ∈ Finset.range n, CollapseRate i / (CollapseRate i - 1)) = CollapseCoeff n := by
  sorry

theorem exponential_convolution (rate a b t : ℝ)
    (hcoeff : (rate - 1) * b = rate * a) :
    Real.exp (-(rate * t)) +
      (∫ s in 0..t, rate * Real.exp (-(rate * s)) * (a * Real.exp (-(t - s)))) =
      b * Real.exp (-t) + (1 - b) * Real.exp (-(rate * t)) := by
  sorry

theorem collapse_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    f n t ≤ CollapseCoeff n * Real.exp (-t) := by
  sorry

theorem collapse_tail_uniform {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : f n t ≤ 3 * Real.exp (-t) := by
  sorry

theorem entering_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    {k maximum : ℕ} (hk : k ≤ maximum) (t : ℝ) (ht : 0 ≤ t) :
    enteringTail f k t ≤ CollapseCoeff (maximum - 2) * Real.exp (-t) := by
  sorry

theorem mixed_collapse_tail {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤
      CollapseCoeff (maximum - 2) * Real.exp (-t) := by
  sorry

theorem mixed_collapse_tail_uniform {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤ 3 * Real.exp (-t) := by
  sorry

theorem isolation_stem_budget {ε t q : ℝ} (hε : 0 < ε)
    (ht : Real.log (72 / ε) ≤ t) (hq : q ≤ 3 * Real.exp (-t)) : q ≤ ε / 24 := by
  sorry

theorem ternary_log_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ (m : ℕ) (w : Sample (Fin 3) m),
      Real.log (sampleLaw (ternaryLaw a b c) m w) -
        Real.log (sampleLaw (ternaryLaw b a c) m w) =
      netScore m w * (Real.log a - Real.log b) := by
  sorry

theorem ternary_likelihood_sign {a b c : ℝ} (hb : 0 < b) (hab : b < a) (hc : 0 < c)
    (m : ℕ) (w : Sample (Fin 3) m) :
    likelihoodTest (sampleLaw (ternaryLaw a b c) m)
      (sampleLaw (ternaryLaw b a c) m) w = signTest m w := by
  sorry

theorem sign_is_test (m : ℕ) : Test (signTest m) := by
  sorry

theorem signed_cells {X Y r : ℝ} (h : Valid X Y r) :
    0 < 2 * Low X Y r ∧
      2 * Low X Y r < 2 * (Low X Y r + Gap X Y r) ∧
      0 < 1 - 4 * Low X Y r - 2 * Gap X Y r := by
  sorry

theorem signed_left_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (signedLeft X Y r) := by
  sorry

theorem signed_right_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (signedRight X Y r) := by
  sorry

theorem sign_marginal_left (X Y r : ℝ) (a : Fin 3) :
    marginal signProjection (leftLaw X Y r) a = signedLeft X Y r a := by
  sorry

theorem sign_marginal_right (X Y r : ℝ) (a : Fin 3) :
    marginal signProjection (rightLaw X Y r) a = signedRight X Y r a := by
  sorry

theorem signed_exact_affinity {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (signedLeft X Y r) (signedRight X Y r) =
      1 - 2 * (Real.sqrt (Low X Y r + Gap X Y r) - Real.sqrt (Low X Y r)) ^ 2 := by
  sorry

theorem signed_affinity_upper {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (signedLeft X Y r) (signedRight X Y r) ≤ 1 - Signal X Y r / 108 := by
  sorry

theorem signed_sample_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (signedLeft X Y r) m) (sampleLaw (signedRight X Y r) m)
      (signTest m) ≤ (1 - Signal X Y r / 108) ^ m / 2 := by
  sorry

theorem parameter_free_root_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (fun w => signTest m (sampleMap signProjection m w)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  sorry

theorem parameter_free_expanded_upper {X Y r : ℝ} (h : Valid X Y r)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  sorry

theorem parameter_free_unknown_upper {X₀ Y₀ r₀ X₁ Y₁ r₁ ε : ℝ}
    (h₀ : Valid X₀ Y₀ r₀) (h₁ : Valid X₁ Y₁ r₁)
    (hε₀ : ε ≤ Signal X₀ Y₀ r₀) (hε₁ : ε ≤ Signal X₁ Y₁ r₁)
    (π : β → Fin 15) {u v : β → ℝ}
    (hπp : ∀ a, marginal π u a = leftLaw X₀ Y₀ r₀ a)
    (hπq : ∀ a, marginal π v a = rightLaw X₁ Y₁ r₁ a) (m : ℕ) :
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - ε / 108) ^ m / 2 := by
  sorry

theorem isolated_clade_lower {X Y r δ stem : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  sorry

theorem isolated_expansion_bounds {X Y r δ stem : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ u v : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (hu : u = contaminated δ (channelLaw (leftLaw X Y r) K) b₀)
    (hv : v = contaminated δ (channelLaw (rightLaw X Y r) K) b₁)
    (π : β → Fin 15)
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
        WorstError (sampleLaw u m) (sampleLaw v m) test ∧
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  sorry

theorem expanded_necessary_sample_count {X Y r δ stem η : ℝ}
    (h : Valid X Y r) (hη : 0 < η)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test)
    (herr : WorstError
      (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
      (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test ≤ η) :
    Real.log (1 / (4 * η)) / (-2 * Real.log (1 - Signal X Y r / 12)) ≤ (m : ℝ) := by
  sorry

end RootingSamplesChallenge
