import Mathlib

/-!
Finite, explicit probability laws and observable count contrasts.
No probability or moment identity is an assumption in these definitions.
-/
namespace IndelMoments

noncomputable section

open scoped BigOperators

def sign (b : Bool) : ℝ := if b then 1 else -1

def bernoulli (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def productWeight {I : Type*} [Fintype I] (p : I → ℝ) (x : I → Bool) : ℝ :=
  ∏ i, bernoulli (p i) (x i)

def average {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x, productWeight p x * f x

def character {I : Type*} (S : Finset I) (x : I → Bool) : ℝ :=
  ∏ i ∈ S, sign (x i)

structure Window (I J : Type*) where
  original : Finset I
  inserted : Finset J

def windowSignal {I J : Type*} (W : Window I J)
    (x e : I → Bool) (z : J → Bool) : ℝ :=
  character W.original x * character W.original e * character W.inserted z

def sourceSignal {A I : Type*} [Fintype A]
    (windows : A → Finset I) (x : I → Bool) : ℝ :=
  ∑ a, character (windows a) x

def targetSignal {B I J : Type*} [Fintype B]
    (windows : B → Window I J) (weight : B → ℝ)
    (x e : I → Bool) (z : J → Bool) : ℝ :=
  ∑ b, weight b * windowSignal (windows b) x e z

/-- Uniform source signs, independent symmetric mutation multipliers of mean rho,
and independent uniform signs at inserted positions. This is an explicit finite sum. -/
def letterAverage {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho : ℝ) (f : (I → Bool) → (I → Bool) → (J → Bool) → ℝ) : ℝ :=
  average (fun _ : I => 1 / 2) fun x =>
    average (fun _ : I => (1 + rho) / 2) fun e =>
      average (fun _ : J => 1 / 2) fun z => f x e z

def wordCount {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) (w : Fin k → Bool) : ℝ :=
  ∑ a, if words a = w then 1 else 0

def countContrast {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) : ℝ :=
  ∑ w, wordCount words w * ∏ j, sign (w j)

def weightedWordCount {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) (w : Fin k → Bool) : ℝ :=
  ∑ a, weight a * if words a = w then 1 else 0

def weightedCountContrast {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) : ℝ :=
  ∑ w, weightedWordCount weight words w * ∏ j, sign (w j)

/-- Three normalized moments of a Bernoulli deletion/insertion channel.
p is survival, rho is substitution correlation, u is the probability of one insertion.
The full stochastic bridge is proved separately; these are not premises of that proof. -/
def momentOne (p rho : ℝ) : ℝ := p * rho
def momentTwo (p rho u : ℝ) : ℝ := (p * rho) ^ 2 * (1 - u)
def lengthRatio (p u : ℝ) : ℝ := p + u

def recoveredZero (a b : ℝ) : ℝ := b / a ^ 2
def recoveredInsertion (a b : ℝ) : ℝ := 1 - recoveredZero a b
def recoveredSurvival (a b r : ℝ) : ℝ := r - 1 + recoveredZero a b
def recoveredCorrelation (a b r : ℝ) : ℝ := a / recoveredSurvival a b r

def Admissible (p rho u : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ 0 < rho ∧ rho ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1

def FeasibleMoments (a b r : ℝ) : Prop :=
  0 < a ∧ 0 ≤ b ∧ b ≤ a ^ 2 ∧
    a ≤ recoveredSurvival a b r ∧ recoveredSurvival a b r ≤ 1

abbrev Slot (m : ℕ) := Fin m × Bool

/-- An inserted position precedes its original position. -/
def slotPosition {m : ℕ} (s : Slot m) : ℕ :=
  2 * s.1.val + if s.2 then 1 else 0

def slotActive {m : ℕ} (d b : Fin m → Bool) (s : Slot m) : Bool :=
  if s.2 then d s.1 else b s.1

def slotBit {m : ℕ} (x e z : Fin m → Bool) (s : Slot m) : Bool :=
  if s.2 then (x s.1 == e s.1) else z s.1

def oneSlotWord {m : ℕ} (x e z : Fin m → Bool) (s : Slot m) : Fin 1 → Bool :=
  fun _ => slotBit x e z s

def twoSlotWord {m : ℕ} (x e z : Fin m → Bool)
    (st : Slot m × Slot m) : Fin 2 → Bool :=
  fun j => if j = 0 then slotBit x e z st.1 else slotBit x e z st.2

def slotWindow {m : ℕ} (s : Slot m) : Window (Fin m) (Fin m) :=
  if s.2 then ⟨{s.1}, ∅⟩ else ⟨∅, {s.1}⟩

def pairWindow {m : ℕ} (s t : Slot m) : Window (Fin m) (Fin m) :=
  ⟨(slotWindow s).original ∪ (slotWindow t).original,
   (slotWindow s).inserted ∪ (slotWindow t).inserted⟩

def Adjacent {m : ℕ} (d b : Fin m → Bool) (s t : Slot m) : Prop :=
  slotPosition s < slotPosition t ∧ slotActive d b s = true ∧
    slotActive d b t = true ∧
    ∀ v : Slot m, slotPosition s < slotPosition v →
      slotPosition v < slotPosition t → slotActive d b v = false

noncomputable def adjacentWeight {m : ℕ}
    (d b : Fin m → Bool) (s t : Slot m) : ℝ := by
  classical
  exact if Adjacent d b s t then 1 else 0

def originalPairs {n : ℕ} (i : Fin n) : Finset (Fin (n + 1)) :=
  {i.castSucc, i.succ}

def oneProfile {m : ℕ} (d b : Fin m → Bool)
    (x e z : Fin m → Bool) : ℝ :=
  targetSignal slotWindow (fun s => if slotActive d b s then 1 else 0) x e z

noncomputable def twoProfile {m : ℕ} (d b : Fin m → Bool)
    (x e z : Fin m → Bool) : ℝ :=
  targetSignal (fun st : Slot m × Slot m => pairWindow st.1 st.2)
    (fun st => adjacentWeight d b st.1 st.2) x e z

def outputLength {m : ℕ} (d b : Fin m → Bool) : ℝ :=
  (∑ i, if d i then 1 else 0) + ∑ i, if b i then 1 else 0

def historyAverage {m : ℕ} (p u : ℝ)
    (f : (Fin m → Bool) → (Fin m → Bool) → ℝ) : ℝ :=
  average (fun _ : Fin m => p) fun d =>
    average (fun _ : Fin m => u) fun b => f d b

def fullOneMoment (m : ℕ) (p rho u : ℝ) : ℝ :=
  historyAverage p u fun d b =>
    letterAverage rho fun x e z =>
      sourceSignal (fun i : Fin m => {i}) x * oneProfile d b x e z

noncomputable def fullTwoMoment (n : ℕ) (p rho u : ℝ) : ℝ :=
  historyAverage p u fun d b : Fin (n + 1) → Bool =>
    letterAverage rho fun x e z =>
      sourceSignal originalPairs x * twoProfile d b x e z

def fullLengthMoment (m : ℕ) (p u : ℝ) : ℝ :=
  historyAverage p u (@outputLength m)

/-- Two independent branches share only the uniform ancestral signs. -/
def twoLeafLetterAverage {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho₁ rho₂ : ℝ)
    (f : (I → Bool) → (I → Bool) → (J → Bool) →
      (I → Bool) → (J → Bool) → ℝ) : ℝ :=
  average (fun _ : I => 1 / 2) fun x =>
    average (fun _ : I => (1 + rho₁) / 2) fun e₁ =>
      average (fun _ : J => 1 / 2) fun z₁ =>
        average (fun _ : I => (1 + rho₂) / 2) fun e₂ =>
          average (fun _ : J => 1 / 2) fun z₂ => f x e₁ z₁ e₂ z₂

def twoLeafHistoryAverage {m : ℕ} (p₁ u₁ p₂ u₂ : ℝ)
    (f : (Fin m → Bool) → (Fin m → Bool) →
      (Fin m → Bool) → (Fin m → Bool) → ℝ) : ℝ :=
  historyAverage p₁ u₁ fun d₁ b₁ =>
    historyAverage p₂ u₂ fun d₂ b₂ => f d₁ b₁ d₂ b₂

def leafOneMoment (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) : ℝ :=
  twoLeafHistoryAverage (m := m) p₁ u₁ p₂ u₂ fun d₁ b₁ d₂ b₂ =>
    twoLeafLetterAverage rho₁ rho₂ fun x e₁ z₁ e₂ z₂ =>
      oneProfile d₁ b₁ x e₁ z₁ * oneProfile d₂ b₂ x e₂ z₂

def leafTwoMoment (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) : ℝ :=
  twoLeafHistoryAverage (m := m) p₁ u₁ p₂ u₂ fun d₁ b₁ d₂ b₂ =>
    twoLeafLetterAverage rho₁ rho₂ fun x e₁ z₁ e₂ z₂ =>
      twoProfile d₁ b₁ x e₁ z₁ * twoProfile d₂ b₂ x e₂ z₂

/-- A finite polynomial: each ordered ancestral endpoint pair contributes once.
The exponent counts ancestral positions strictly between the endpoints. -/
def gapPolynomial (m : ℕ) (d : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if i < j then d ^ (j.val - i.val - 1) else 0

def leafAmplitude (p₁ rho₁ p₂ rho₂ : ℝ) : ℝ := p₁ * p₂ * (rho₁ * rho₂)
def leafNoInsertion (u₁ u₂ : ℝ) : ℝ := (1 - u₁) * (1 - u₂)
def leafSharedGap (p₁ u₁ p₂ u₂ : ℝ) : ℝ :=
  ((1 - p₁) * (1 - p₂)) * leafNoInsertion u₁ u₂

def fullLengthSecondMoment (m : ℕ) (p u : ℝ) : ℝ :=
  historyAverage p u fun d b : Fin m → Bool => outputLength d b ^ 2

def fullLengthVariance (m : ℕ) (p u : ℝ) : ℝ :=
  fullLengthSecondMoment m p u - fullLengthMoment m p u ^ 2

def lengthVarianceRatio (p u : ℝ) : ℝ := p * (1 - p) + u * (1 - u)

end

end IndelMoments
