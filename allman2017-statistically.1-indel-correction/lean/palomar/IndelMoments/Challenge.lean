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

end

end IndelMoments
-- END SHARED DEFINITIONS

namespace IndelMomentsChallenge

noncomputable section

open IndelMoments
open scoped BigOperators

/-- Lemma 1 proof: finite uniform orthogonality. -/
theorem walsh_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) :
    average (fun _ : I => (1 : ℝ) / 2)
      (fun x => character S x * character T x) = if S = T then 1 else 0 := by
  sorry

/-- Lemma 1: local conditional sequence/statistic bridge. -/
theorem window_cross_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho : ℝ) (S : Finset I) (W : Window I J) :
    letterAverage rho (fun x e z => character S x * windowSignal W x e z) =
      if S = W.original ∧ W.inserted = ∅ then rho ^ S.card else 0 := by
  sorry

/-- Lemma 1: arbitrary finite collections of windows. -/
theorem conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho : ℝ) (a : A → Finset I) (b : B → Window I J) (weight : B → ℝ) :
    letterAverage rho (fun x e z => sourceSignal a x * targetSignal b weight x e z) =
      ∑ i, ∑ j, weight j *
        (if a i = (b j).original ∧ (b j).inserted = ∅ then rho ^ (a i).card else 0) := by
  sorry

/-- Section 2: observable k-mer count identity. -/
theorem count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) :
    countContrast words = ∑ a, ∏ j, sign (words a j) := by
  sorry

/-- Section 2: weighted observed-window count identity. -/
theorem weighted_count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) :
    weightedCountContrast weight words = ∑ a, weight a * ∏ j, sign (words a j) := by
  sorry

/-- Section 2: actual one-mer count bridge. -/
theorem one_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    oneProfile d b x e z =
      weightedCountContrast (fun s => if slotActive d b s then 1 else 0)
        (oneSlotWord x e z) := by
  sorry

/-- Section 2: actual overlapping two-mer count bridge. -/
theorem two_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    twoProfile d b x e z =
      weightedCountContrast (fun st => adjacentWeight d b st.1 st.2)
        (twoSlotWord x e z) := by
  sorry

/-- Lemma 2: exact post-indel adjacency. -/
theorem adjacent_originals_iff {n : ℕ} (d b : Fin (n + 1) → Bool) (i : Fin n) :
    Adjacent d b (i.castSucc, true) (i.succ, true) ↔
      d i.castSucc = true ∧ d i.succ = true ∧ b i.succ = false := by
  sorry

/-- Theorem 3 proof: conditional first moment. -/
theorem conditional_one_moment {m : ℕ} (rho : ℝ) (d b : Fin m → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal (fun i : Fin m => {i}) x * oneProfile d b x e z) =
      rho * ∑ i, if d i then 1 else 0 := by
  sorry

/-- Theorem 3 proof: conditional second moment. -/
theorem conditional_two_moment {n : ℕ} (rho : ℝ)
    (d b : Fin (n + 1) → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal originalPairs x * twoProfile d b x e z) =
      rho ^ 2 * ∑ i : Fin n,
        (if d i.castSucc then 1 else 0) * (if d i.succ then 1 else 0) *
          (if b i.succ then 0 else 1) := by
  sorry

/-- Theorem 3: exact first observable moment. -/
theorem exact_one_moment (m : ℕ) (p rho u : ℝ) :
    fullOneMoment m p rho u = (m : ℝ) * momentOne p rho := by
  sorry

/-- Theorem 3: exact second observable moment. -/
theorem exact_two_moment (n : ℕ) (p rho u : ℝ) :
    fullTwoMoment n p rho u = (n : ℝ) * momentTwo p rho u := by
  sorry

/-- Theorem 3: exact length moment. -/
theorem exact_length_moment (m : ℕ) (p u : ℝ) :
    fullLengthMoment m p u = (m : ℝ) * lengthRatio p u := by
  sorry

/-- Theorem 4: explicit inverse. -/
theorem recovered_parameters (p rho u : ℝ) (hp : p ≠ 0) (hr : rho ≠ 0) :
    recoveredInsertion (momentOne p rho) (momentTwo p rho u) = u ∧
    recoveredSurvival (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = p ∧
    recoveredCorrelation (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) = rho := by
  sorry

/-- Theorem 4: parameter identifiability. -/
theorem moment_map_injective {p rho u p' rho' u' : ℝ}
    (hp : p ≠ 0) (hr : rho ≠ 0) (hp' : p' ≠ 0) (hr' : rho' ≠ 0)
    (ha : momentOne p rho = momentOne p' rho')
    (hb : momentTwo p rho u = momentTwo p' rho' u')
    (hc : lengthRatio p u = lengthRatio p' u') :
    p = p' ∧ rho = rho' ∧ u = u' := by
  sorry

/-- Theorem 4: necessary moment inequalities. -/
theorem moments_feasible {p rho u : ℝ} (h : Admissible p rho u) :
    FeasibleMoments (momentOne p rho) (momentTwo p rho u) (lengthRatio p u) := by
  sorry

/-- Theorem 4: sufficient moment inequalities. -/
theorem feasible_recovery {a b r : ℝ} (h : FeasibleMoments a b r) :
    Admissible (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) ∧
    momentOne (recoveredSurvival a b r) (recoveredCorrelation a b r) = a ∧
    momentTwo (recoveredSurvival a b r) (recoveredCorrelation a b r)
      (recoveredInsertion a b) = b ∧
    lengthRatio (recoveredSurvival a b r) (recoveredInsertion a b) = r := by
  sorry

/-- Theorem 4: complete image characterization. -/
theorem feasible_iff_exists {a b r : ℝ} :
    FeasibleMoments a b r ↔ ∃ p rho u : ℝ, Admissible p rho u ∧
      momentOne p rho = a ∧ momentTwo p rho u = b ∧ lengthRatio p u = r := by
  sorry

end

end IndelMomentsChallenge
