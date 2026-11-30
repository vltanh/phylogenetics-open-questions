import Mathlib

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS

namespace IndelMomentsChallenge

noncomputable section

open IndelMoments
open scoped BigOperators

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem walsh_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) :
    average (fun _ : I => (1 : ℝ) / 2)
      (fun x => character S x * character T x) = if S = T then 1 else 0 := by
  sorry

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem window_cross_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho : ℝ) (S : Finset I) (W : Window I J) :
    letterAverage rho (fun x e z => character S x * windowSignal W x e z) =
      if S = W.original ∧ W.inserted = ∅ then rho ^ S.card else 0 := by
  sorry

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho : ℝ) (a : A → Finset I) (b : B → Window I J) (weight : B → ℝ) :
    letterAverage rho (fun x e z => sourceSignal a x * targetSignal b weight x e z) =
      ∑ i, ∑ j, weight j *
        (if a i = (b j).original ∧ (b j).inserted = ∅ then rho ^ (a i).card else 0) := by
  sorry

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) :
    countContrast words = ∑ a, ∏ j, sign (words a j) := by
  sorry

/-- Sections 2, 3 and 6: supporting finite-law/count bridge. -/
theorem weighted_count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) :
    weightedCountContrast weight words = ∑ a, weight a * ∏ j, sign (words a j) := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem one_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    oneProfile d b x e z =
      weightedCountContrast (fun s => if slotActive d b s then 1 else 0)
        (oneSlotWord x e z) := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem two_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    twoProfile d b x e z =
      weightedCountContrast (fun st => adjacentWeight d b st.1 st.2)
        (twoSlotWord x e z) := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem adjacent_originals_iff {n : ℕ} (d b : Fin (n + 1) → Bool) (i : Fin n) :
    Adjacent d b (i.castSucc, true) (i.succ, true) ↔
      d i.castSucc = true ∧ d i.succ = true ∧ b i.succ = false := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem conditional_one_moment {m : ℕ} (rho : ℝ) (d b : Fin m → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal (fun i : Fin m => {i}) x * oneProfile d b x e z) =
      rho * ∑ i, if d i then 1 else 0 := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem conditional_two_moment {n : ℕ} (rho : ℝ)
    (d b : Fin (n + 1) → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal originalPairs x * twoProfile d b x e z) =
      rho ^ 2 * ∑ i : Fin n,
        (if d i.castSucc then 1 else 0) * (if d i.succ then 1 else 0) *
          (if b i.succ then 0 else 1) := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem exact_one_moment (m : ℕ) (p rho u : ℝ) :
    fullOneMoment m p rho u = (m : ℝ) * momentOne p rho := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem exact_two_moment (n : ℕ) (p rho u : ℝ) :
    fullTwoMoment n p rho u = (n : ℝ) * momentTwo p rho u := by
  sorry

/-- Theorems 4 and 7: actual count/length bridge and observed-ancestor moments. -/
theorem exact_length_moment (m : ℕ) (p u : ℝ) :
    fullLengthMoment m p u = (m : ℝ) * lengthRatio p u := by
  sorry

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem recovered_parameters (p rho u : ℝ) (hp : p ≠ 0) (hr : rho ≠ 0) :
    recoveredInsertion (momentOne p rho) (momentTwo p rho u) = u ∧
    recoveredSurvival (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = p ∧
    recoveredCorrelation (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = rho := by
  sorry

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem moment_map_injective {p rho u p' rho' u' : ℝ}
    (hp : p ≠ 0) (hr : rho ≠ 0) (hp' : p' ≠ 0) (hr' : rho' ≠ 0)
    (ha : momentOne p rho = momentOne p' rho')
    (hb : momentTwo p rho u = momentTwo p' rho' u')
    (hc : lengthRatio p u = lengthRatio p' u') :
    p = p' ∧ rho = rho' ∧ u = u' := by
  sorry

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem moments_feasible {p rho u : ℝ} (h : Admissible p rho u) :
    FeasibleMoments (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) := by
  sorry

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem feasible_recovery {a b r : ℝ} (h : FeasibleMoments a b r) :
    Admissible (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) ∧
    momentOne (recoveredSurvival a b r) (recoveredCorrelation a b r) = a ∧
    momentTwo (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) = b ∧
    lengthRatio (recoveredSurvival a b r) (recoveredInsertion a b) = r := by
  sorry

/-- Theorem 7: observed-ancestor inverse and complete image. -/
theorem feasible_iff_exists {a b r : ℝ} :
    FeasibleMoments a b r ↔ ∃ p rho u : ℝ, Admissible p rho u ∧
      momentOne p rho = a ∧ momentTwo p rho u = b ∧ lengthRatio p u = r := by
  sorry

/-- Lemma 2: exact two-leaf finite probability bridge. -/
theorem two_leaf_window_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho₁ rho₂ : ℝ) (W₁ W₂ : Window I J) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      windowSignal W₁ x e₁ z₁ * windowSignal W₂ x e₂ z₂) =
      if W₁.original = W₂.original ∧ W₁.inserted = ∅ ∧ W₂.inserted = ∅
      then (rho₁ * rho₂) ^ W₁.original.card else 0 := by
  sorry

/-- Lemma 2: arbitrary finite weighted window collections. -/
theorem two_leaf_conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho₁ rho₂ : ℝ) (a : A → Window I J) (b : B → Window I J)
    (v : A → ℝ) (w : B → ℝ) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      targetSignal a v x e₁ z₁ * targetSignal b w x e₂ z₂) =
      ∑ i, ∑ j, (v i * w j) *
        (if (a i).original = (b j).original ∧
          (a i).inserted = ∅ ∧ (b j).inserted = ∅
        then (rho₁ * rho₂) ^ (a i).original.card else 0) := by
  sorry

/-- Theorem 4 proof: all actual overlapping two-mer windows. -/
theorem two_leaf_conditional_two {m : ℕ} (rho₁ rho₂ : ℝ)
    (d₁ b₁ d₂ b₂ : Fin m → Bool) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      twoProfile d₁ b₁ x e₁ z₁ * twoProfile d₂ b₂ x e₂ z₂) =
      (rho₁ * rho₂) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        adjacentWeight d₁ b₁ (i, true) (j, true) *
          adjacentWeight d₂ b₂ (i, true) (j, true) := by
  sorry

/-- Lemma 3: exact adjacency across arbitrary shared deletion gaps. -/
theorem adjacent_originals_gap_iff {m : ℕ} (d b : Fin m → Bool)
    (i j : Fin m) (hij : i < j) :
    Adjacent d b (i, true) (j, true) ↔
      d i = true ∧ d j = true ∧
        (∀ k ∈ Finset.Ioo i j, d k = false) ∧
        (∀ k ∈ Finset.Ioc i j, b k = false) := by
  sorry

/-- Lemma 3: finite Bernoulli probability of actual adjacency. -/
theorem history_adjacent_gap {m : ℕ} (p u : ℝ)
    (i j : Fin m) (hij : i < j) :
    historyAverage p u (fun d b => adjacentWeight d b (i, true) (j, true)) =
      p ^ 2 * (1 - p) ^ (j.val - i.val - 1) * (1 - u) ^ (j.val - i.val) := by
  sorry

/-- Theorem 4: exact hidden-ancestor first cross moment. -/
theorem two_leaf_exact_one (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafOneMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      (m : ℝ) * leafAmplitude p₁ rho₁ p₂ rho₂ := by
  sorry

/-- Theorem 4: exact hidden-ancestor second cross moment. -/
theorem two_leaf_exact_two (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafTwoMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafAmplitude p₁ rho₁ p₂ rho₂ ^ 2 * leafNoInsertion u₁ u₂ *
        gapPolynomial m (leafSharedGap p₁ u₁ p₂ u₂) := by
  sorry

/-- Theorem 4: positive finite gap polynomial for m at least two. -/
theorem gap_polynomial_positive (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    0 < gapPolynomial (n + 2) d := by
  sorry

/-- Theorem 1 proof: three positive factors from pair products. -/
theorem positive_triple_products_injective (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (h₁₂ : a₁ * a₂ = b₁ * b₂) (h₁₃ : a₁ * a₃ = b₁ * b₃)
    (h₂₃ : a₂ * a₃ = b₂ * b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  sorry

/-- Theorem 4 proof: actual emitted-length second moment. -/
theorem exact_length_second_moment (m : ℕ) (p u : ℝ) :
    fullLengthSecondMoment m p u =
      (m : ℝ) * lengthVarianceRatio p u + ((m : ℝ) * lengthRatio p u) ^ 2 := by
  sorry

/-- Theorem 4: actual emitted-length variance. -/
theorem exact_length_variance (m : ℕ) (p u : ℝ) :
    fullLengthVariance m p u = (m : ℝ) * lengthVarianceRatio p u := by
  sorry

/-- Theorem 5: complete unordered length-root characterization. -/
theorem length_moments_unordered_iff {p u q v : ℝ} :
    (lengthRatio p u = lengthRatio q v ∧
      lengthVarianceRatio p u = lengthVarianceRatio q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  sorry

/-- Theorem 5: actual length observations identify unordered roots. -/
theorem length_observations_unordered_iff (m : ℕ) (hm : 0 < m)
    (p u q v : ℝ) :
    (fullLengthMoment m p u = fullLengthMoment m q v ∧
      fullLengthVariance m p u = fullLengthVariance m q v) ↔
    ((q = p ∧ v = u) ∨ (q = u ∧ v = p)) := by
  sorry

/-- Theorems 1 and 5 proof: shared gap is determined by lengths. -/
theorem shared_gap_determined {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂) :
    leafSharedGap p₁ u₁ p₂ u₂ = leafSharedGap q₁ v₁ q₂ v₂ := by
  sorry

/-- Theorem 5: actual moments identify insertion and amplitude products. -/
theorem leaf_observation_invariants (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂)
    (hs₁ : lengthRatio p₁ u₁ = lengthRatio q₁ v₁)
    (hv₁ : lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁)
    (hs₂ : lengthRatio p₂ u₂ = lengthRatio q₂ v₂)
    (hv₂ : lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂)
    (hc₁ : leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂)
    (hc₂ : leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) :
    leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂ := by
  sorry

/-- Theorem 5: complete two-leaf observation equivalence. -/
theorem leaf_observation_equivalence (n : ℕ)
    {p₁ rho₁ u₁ p₂ rho₂ u₂ q₁ sigma₁ v₁ q₂ sigma₂ v₂ : ℝ}
    (ha : leafAmplitude p₁ rho₁ p₂ rho₂ ≠ 0)
    (hd : 0 ≤ leafSharedGap p₁ u₁ p₂ u₂) :
    (lengthRatio p₁ u₁ = lengthRatio q₁ v₁ ∧
      lengthVarianceRatio p₁ u₁ = lengthVarianceRatio q₁ v₁ ∧
      lengthRatio p₂ u₂ = lengthRatio q₂ v₂ ∧
      lengthVarianceRatio p₂ u₂ = lengthVarianceRatio q₂ v₂ ∧
      leafOneMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafOneMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂ ∧
      leafTwoMoment (n + 2) p₁ rho₁ u₁ p₂ rho₂ u₂ =
        leafTwoMoment (n + 2) q₁ sigma₁ v₁ q₂ sigma₂ v₂) ↔
    (((q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁)) ∧
      ((q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂)) ∧
      leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂ ∧
      leafAmplitude p₁ rho₁ p₂ rho₂ = leafAmplitude q₁ sigma₁ q₂ sigma₂) := by
  sorry

/-- Theorem 5: nontrivial nonboundary ambiguity requires both swaps. -/
theorem nonboundary_label_classification {p₁ u₁ p₂ u₂ q₁ v₁ q₂ v₂ : ℝ}
    (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ≠ 1)
    (h₁ : (q₁ = p₁ ∧ v₁ = u₁) ∨ (q₁ = u₁ ∧ v₁ = p₁))
    (h₂ : (q₂ = p₂ ∧ v₂ = u₂) ∨ (q₂ = u₂ ∧ v₂ = p₂))
    (hH : leafNoInsertion u₁ u₂ = leafNoInsertion v₁ v₂) :
    (q₁ = p₁ ∧ v₁ = u₁ ∧ q₂ = p₂ ∧ v₂ = u₂) ∨
      (q₁ = u₁ ∧ v₁ = p₁ ∧ q₂ = u₂ ∧ v₂ = p₂ ∧
        leafNoInsertion u₁ u₂ = (1 - p₁) * (1 - p₂)) := by
  sorry

/-- Theorem 5: substitution product for each retained labeling. -/
theorem correlation_product_recovered (p₁ rho₁ p₂ rho₂ : ℝ)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    leafAmplitude p₁ rho₁ p₂ rho₂ / (p₁ * p₂) = rho₁ * rho₂ := by
  sorry

/-- Theorem 5: exact positive correlation-product feasibility. -/
theorem positive_correlation_factorization (r : ℝ) :
    (∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ a * b = r) ↔
      0 < r ∧ r ≤ 1 := by
  sorry

/-- Proposition 6: equal observables with unequal substitution products. -/
theorem two_leaf_observational_collision (m : ℕ) :
    fullLengthMoment m (4 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (4 / 5) ∧
    fullLengthVariance m (4 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (4 / 5) ∧
    fullLengthMoment m (1 / 5) (3 / 5) = fullLengthMoment m (3 / 5) (1 / 5) ∧
    fullLengthVariance m (1 / 5) (3 / 5) = fullLengthVariance m (3 / 5) (1 / 5) ∧
    leafOneMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafOneMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    leafTwoMoment m (4 / 5) 1 (3 / 5) (1 / 5) 1 (3 / 5) =
      leafTwoMoment m (3 / 5) 1 (4 / 5) (3 / 5) (4 / 9) (1 / 5) ∧
    (1 : ℝ) * 1 ≠ 1 * (4 / 9) := by
  sorry

/-- Theorem 1: all nine hidden-ancestor star parameters identified. -/
theorem three_leaf_star_identifiable (n : ℕ)
    (p rho u q sigma v : Fin 3 → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hrho : ∀ i, 0 < rho i ∧ rho i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i < 1)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (hsigma : ∀ i, 0 < sigma i ∧ sigma i ≤ 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i < 1)
    (hmean : ∀ i, fullLengthMoment (n + 2) (p i) (u i) =
      fullLengthMoment (n + 2) (q i) (v i))
    (hvariance : ∀ i, fullLengthVariance (n + 2) (p i) (u i) =
      fullLengthVariance (n + 2) (q i) (v i))
    (hone : ∀ i j, i < j →
      leafOneMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafOneMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j))
    (htwo : ∀ i j, i < j →
      leafTwoMoment (n + 2) (p i) (rho i) (u i) (p j) (rho j) (u j) =
        leafTwoMoment (n + 2) (q i) (sigma i) (v i) (q j) (sigma j) (v j)) :
    (∀ i, p i = q i) ∧ (∀ i, rho i = sigma i) ∧ (∀ i, u i = v i) := by
  sorry

end

end IndelMomentsChallenge
