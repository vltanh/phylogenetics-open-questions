import SparseSPIn.Consistency

noncomputable section
open scoped BigOperators Classical

namespace SparseSPInChallenge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Observation (s : ι → ℕ) := Σ i, Fin (s i)
abbrev Counts (s : ι → ℕ) := Observation s → ℕ

def total (s : ι → ℕ) (c : Counts s) (i : ι) : ℕ := ∑ j, c ⟨i, j⟩

def factor (s : ι → ℕ) (c : Counts s) (i : ι) (j : Fin (s i)) : ℝ :=
  (s i : ℝ) * ((c ⟨i, j⟩ : ℝ) + 1) / ((total s c i : ℝ) + s i)

def bump (s : ι → ℕ) (c : Counts s) (x : Observation s) : Counts s :=
  Function.update c x (c x + 1)

def transition (s : ι → ℕ) (q : List (Observation s) → ι → ℝ)
    (h : List (Observation s)) (i : ι) : ℝ := q h i / s i

def expectedWealth (s : ι → ℕ) (q : List (Observation s) → ι → ℝ) :
    ℕ → List (Observation s) → Counts s → ℝ → ℝ
  | 0, _, _, w => w
  | t + 1, h, c, w => ∑ i, ∑ j : Fin (s i),
      transition s q h i *
        expectedWealth s q t (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
          (w * factor s c i j)

def crossingProbability (s : ι → ℕ) (q : List (Observation s) → ι → ℝ)
    (a : ℝ) : ℕ → List (Observation s) → Counts s → ℝ → ℝ
  | 0, _, _, w => if a ≤ w then 1 else 0
  | t + 1, h, c, w => if a ≤ w then 1 else
      ∑ i, ∑ j : Fin (s i), transition s q h i *
        crossingProbability s q a t (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
          (w * factor s c i j)

def pastCounts {N : ℕ} (s : ι → ℕ) (x : Fin N → Observation s)
    (t : Fin N) (a : Observation s) : ℕ :=
  (Finset.univ.filter fun k : Fin N => k.val < t.val ∧ x k = a).card

def pathWealth {N : ℕ} (s : ι → ℕ) (x : Fin N → Observation s) : ℝ :=
  ∏ t, factor s (pastCounts s x t) (x t).1 (x t).2

def fiberEvidence (s : ℕ) (c : Fin s → ℕ) : ℝ :=
  ((s ^ (∑ j, c j) * (s - 1).factorial * ∏ j, (c j).factorial : ℕ) : ℝ) /
    (((∑ j, c j) + s - 1).factorial : ℝ)

def closedEvidence (s : ι → ℕ) (c : Counts s) : ℝ :=
  ∏ i, fiberEvidence (s i) (fun j => c ⟨i, j⟩)

def finalCounts (s : ι → ℕ) : List (Observation s) → Counts s → Counts s
  | [], c => c
  | x :: rest, c => finalCounts s rest (bump s c x)

def runWealth (s : ι → ℕ) : List (Observation s) → Counts s → ℝ → ℝ
  | [], _, w => w
  | x :: rest, c, w => runWealth s rest (bump s c x) (w * factor s c x.1 x.2)

def upperRank {α : Type*} [Fintype α] (T : α → ℝ) (x : α) : ℕ :=
  (Finset.univ.filter fun y => T x ≤ T y).card

abbrev DNA := Fin 4
abbrev Word (n : ℕ) := Fin n → DNA

def u (a : DNA) : ℝ := if a.val < 2 then 1 else -1
def v (a : DNA) : ℝ := if a.val = 0 ∨ a.val = 3 then 1 else -1
def letterContrast {n : ℕ} (i : Fin n) (a : DNA) : ℝ :=
  if i.val = 0 then u a else v a
def wordContrast {n : ℕ} (x : Word n) : ℝ := ∏ i, letterContrast i (x i)
def complement (a : DNA) : DNA := Fin.rev a
def complementWord {n : ℕ} (x : Word n) : Word n := fun i => complement (x i)

def uniformMass (n : ℕ) : ℝ := 1 / (Fintype.card (Word n) : ℝ)
def perturbed {n : ℕ} (η : ℝ) (x : Word n) : ℝ :=
  uniformMass n * (1 + η * wordContrast x)

def sumCoordinates {n : ℕ} (f : Word n → ℝ) : List (Fin n) → Word n → ℝ
  | [], x => f x
  | i :: rest, x => ∑ a : DNA, sumCoordinates f rest (Function.update x i a)

def totalVariation {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2


variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Sample (α : Type*) (N : ℕ) := Fin N → α

def iidWeight (p : α → ℝ) (N : ℕ) (x : Sample α N) : ℝ := ∏ t, p (x t)

def iidMean (p : α → ℝ) (N : ℕ) (f : Sample α N → ℝ) : ℝ :=
  ∑ x, iidWeight p N x * f x

def rawCount {N : ℕ} (x : Sample α N) (a : α) : ℝ :=
  ∑ t, if x t = a then 1 else 0

def frequency {N : ℕ} (x : Sample α N) (a : α) : ℝ := rawCount x a / N

def empiricalLoss (p : α → ℝ) {N : ℕ} (x : Sample α N) : ℝ :=
  ∑ a, (frequency x a - p a) ^ 2

def PairBad (p : α → ℝ) (ε : ℝ) {N : ℕ} (x : Sample α N) : Prop :=
  ∃ a b, ε < |(frequency x a - frequency x b) - (p a - p b)|

def blockRisk (p : α → ℝ) (N : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact iidMean p N (fun x => if PairBad p ε x then 1 else 0)

def eventMass (q : α → ℝ) (Bad : α → Prop) : ℝ := by
  classical
  exact ∑ a, q a * (if Bad a then 1 else 0)

def eventCount (Bad : α → Prop) {B : ℕ} (x : Sample α B) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => Bad (x i)).card

def manyBadRisk (q : α → ℝ) (Bad : α → Prop) (B k : ℕ) : ℝ :=
  iidMean q B (fun x => if k ≤ eventCount Bad x then 1 else 0)

def IsMedian {B : ℕ} (r : ℕ) (v : Fin B → ℝ) (m : ℝ) : Prop :=
  (Finset.univ.filter fun i => v i < m).card ≤ r ∧
  (Finset.univ.filter fun i => m < v i).card ≤ r

def MedianPairs {B : ℕ} (r : ℕ) (v : Fin B → α → ℝ)
    (m : α → α → ℝ) : Prop :=
  ∀ a b, IsMedian r (fun i => v i a - v i b) (m a b)

def Accepted (R : α → α → Prop) (m : α → α → ℝ) (ε : ℝ) : Prop :=
  ∀ a b, R a b → |m a b| ≤ ε

def SymmetricFor (R : α → α → Prop) (p : α → ℝ) : Prop :=
  ∀ a b, R a b → p a = p b

def PairClose (p : α → ℝ) (m : α → α → ℝ) (ε : ℝ) : Prop :=
  ∀ a b, |m a b - (p a - p b)| ≤ ε

def firstAccepted (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (m : α → α → ℝ) (ε : ℝ)
    (h : ∃ j, Accepted (R j) m ε) : Fin (J + 1) := by
  classical
  exact (Finset.univ.filter fun j => Accepted (R j) m ε).min'
    (by obtain ⟨j, hj⟩ := h; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

def selectClass (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (m : α → α → ℝ) (ε : ℝ) : Fin (J + 1) :=
  firstAccepted J R m ε
    ⟨Fin.last J, fun a b h => False.elim (hfree a b h)⟩

def selectionRisk (p : α → ℝ) (N B J : ℕ)
    (R : Fin (J + 1) → α → α → Prop)
    (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) B → α → α → ℝ) (ε : ℝ) (j : Fin (J + 1)) : ℝ :=
  iidMean (iidWeight p N) B (fun x =>
    if selectClass J R hfree (med x) ε ≠ j then 1 else 0)

def overfitRisk (p : α → ℝ) (N B J : ℕ)
    (R : Fin (J + 1) → α → α → Prop)
    (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) B → α → α → ℝ) (ε : ℝ) (j : Fin (J + 1)) : ℝ :=
  iidMean (iidWeight p N) B (fun x =>
    if j < selectClass J R hfree (med x) ε then 1 else 0)


theorem null_transition_total (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (h : List (Observation s)) :
    (∑ i, ∑ _j : Fin (s i), transition s q h i) = 1 := by
  exact SparseSPIn.null_transition_total s hs q hq h

theorem null_factor_mean (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (h : List (Observation s)) (c : Counts s) :
    (∑ i, ∑ j : Fin (s i), transition s q h i * factor s c i j) = 1 := by
  exact SparseSPIn.null_factor_mean s hs q hq h c

theorem finite_expected_wealth (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) :
    expectedWealth s q t h c w = w := by
  exact SparseSPIn.finite_expected_wealth s hs q hq t h c w

theorem finite_crossing_bound (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (hq0 : ∀ h i, 0 ≤ q h i)
    (a : ℝ) (ha : 0 < a) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) (hw : 0 ≤ w) :
    a * crossingProbability s q a t h c w ≤ w := by
  exact SparseSPIn.finite_crossing_bound s hs q hq hq0 a ha t h c w hw

theorem fiber_evidence_zero (s : ℕ) (hs : 0 < s) : fiberEvidence s (fun _ => 0) = 1 := by
  exact SparseSPIn.fiber_evidence_zero s hs

theorem fiber_evidence_update (s : ℕ) (hs : 0 < s)
    (c : Fin s → ℕ) (j : Fin s) :
    fiberEvidence s (Function.update c j (c j + 1)) =
      fiberEvidence s c * ((s : ℝ) * ((c j : ℝ) + 1) / ((∑ k, (c k : ℝ)) + s)) := by
  exact SparseSPIn.fiber_evidence_update s hs c j

theorem closed_form_from_empty (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (xs : List (Observation s)) :
    runWealth s xs (fun _ => 0) 1 =
      closedEvidence s (finalCounts s xs (fun _ => 0)) := by
  exact SparseSPIn.closed_form_from_empty s hs xs

theorem singleton_orbit_blindness (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    {N : ℕ} (x : Fin N → Observation s)
    (hdistinct : Function.Injective (fun t => (x t).1)) : pathWealth s x = 1 := by
  exact SparseSPIn.singleton_orbit_blindness s hs x hdistinct

theorem finite_rank_bound {α : Type*} [Fintype α] [DecidableEq α]
    (T : α → ℝ) (k : ℕ) :
    (Finset.univ.filter fun x => upperRank T x ≤ k).card ≤ k := by
  exact SparseSPIn.finite_rank_bound T k

theorem single_deletion_uniform {n : ℕ} (η : ℝ) (x : Word n) (j : Fin n) :
    (∑ a : DNA, perturbed η (Function.update x j a)) = 4 * uniformMass n := by
  exact SparseSPIn.single_deletion_uniform η x j

theorem every_proper_marginal_uniform {n : ℕ} (η : ℝ)
    (J : List (Fin n)) (hJ : J ≠ []) (x : Word n) :
    sumCoordinates (perturbed η) J x = (4 : ℝ) ^ J.length * uniformMass n := by
  exact SparseSPIn.every_proper_marginal_uniform η J hJ x

theorem perturbed_positive {n : ℕ} (η : ℝ) (hη : |η| < 1) (x : Word n) :
    0 < perturbed η x := by
  exact SparseSPIn.perturbed_positive η hη x

theorem perturbed_normalized {n : ℕ} (hn : 0 < n) (η : ℝ) :
    (∑ x : Word n, perturbed η x) = 1 := by
  exact SparseSPIn.perturbed_normalized hn η

theorem complement_contrast {n : ℕ} (hn : 0 < n) (x : Word n) :
    wordContrast (complementWord x) = -wordContrast x := by
  exact SparseSPIn.complement_contrast hn x

theorem perturbed_not_symmetric {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 < η) (x : Word n) :
    perturbed η (complementWord x) ≠ perturbed η x := by
  exact SparseSPIn.perturbed_not_symmetric hn η hη x

theorem totalVariation_to_uniform {n : ℕ} (η : ℝ) (hη : 0 ≤ η) :
    totalVariation (perturbed η) (fun _ => uniformMass n) = η / 2 := by
  exact SparseSPIn.totalVariation_to_uniform η hη

theorem symmetry_distance_lower_bound {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 ≤ η) (q : Word n → ℝ)
    (hq : ∀ x, q (complementWord x) = q x) :
    η / 2 ≤ totalVariation (perturbed η) q := by
  exact SparseSPIn.symmetry_distance_lower_bound hn η hη q hq

theorem exact_empirical_second_moment (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) :
    iidMean p N (empiricalLoss p) = (1 - ∑ a, (p a) ^ 2) / N := by
  exact SparseSPIn.exact_empirical_second_moment p hp N hN

theorem empirical_second_moment_bound (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) :
    iidMean p N (empiricalLoss p) ≤ 1 / N := by
  exact SparseSPIn.empirical_second_moment_bound p hp N hN

theorem pair_error_control (p : α → ℝ) {N : ℕ} (x : Sample α N) (a b : α) :
    ((frequency x a - frequency x b) - (p a - p b)) ^ 2 ≤
      2 * empiricalLoss p x := by
  exact SparseSPIn.pair_error_control p x a b

theorem calibrated_block_failure (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2) :
    blockRisk p N ε ≤ 1 / 16 := by
  exact SparseSPIn.calibrated_block_failure p hp hp0 N hN ε hε hcal

theorem calibrated_majority_failure (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2) (r : ℕ) :
    manyBadRisk (iidWeight p N) (PairBad p ε) (2 * r + 1) (r + 1) ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  exact SparseSPIn.calibrated_majority_failure p hp hp0 N hN ε hε hcal r

theorem majority_bound_geometric (r : ℕ) :
    ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) ≤
      (1 / 4 : ℝ) ^ r / 16 := by
  exact SparseSPIn.majority_bound_geometric r

theorem pair_median_accuracy (p : α → ℝ) (N r : ℕ) (ε : ℝ)
    (x : Sample (Sample α N) (2 * r + 1)) (med : α → α → ℝ)
    (hm : MedianPairs r (fun i => frequency (x i)) med)
    (hbad : eventCount (PairBad p ε) x ≤ r) : PairClose p med ε := by
  exact SparseSPIn.pair_median_accuracy p N r ε x med hm hbad

theorem selector_no_overfit (p : α → ℝ) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p) :
    selectClass J R hfree med ε ≤ j := by
  exact SparseSPIn.selector_no_overfit p J R hfree med ε hclose j htrue

theorem selector_exact (p : α → ℝ) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b|) :
    selectClass J R hfree med ε = j := by
  exact SparseSPIn.selector_exact p J R hfree med ε hclose j htrue hgap

theorem calibrated_overfit_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p) :
    overfitRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  exact SparseSPIn.calibrated_overfit_error p hp hp0 N hN r J R hfree med hm ε hε hcal j htrue

theorem calibrated_selector_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b|) :
    selectionRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  exact SparseSPIn.calibrated_selector_error p hp hp0 N hN r J R hfree med hm ε hε hcal j htrue hgap

theorem integer_rejection_equivalence (D : ℝ) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 ≤ ε) (hcal : (N : ℝ) * ε ^ 2 = 32) :
    ε < |D / N| ↔ 32 * (N : ℝ) < D ^ 2 := by
  exact SparseSPIn.integer_rejection_equivalence D N hN ε hε hcal

theorem calibrated_selector_squared_power (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : (N : ℝ) * ε ^ 2 = 32)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 128 < (N : ℝ) * (p a - p b) ^ 2) :
    selectionRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  exact SparseSPIn.calibrated_selector_squared_power p hp hp0 N hN r J R hfree med hm ε hε hcal j htrue hgap

theorem universal_finite_consistency (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hfirst : ∀ i < j, ¬ SymmetricFor (R i) p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M K : ℕ, 0 < M ∧ ∀ N ≥ M, ∀ r ≥ K, ∀ ε : ℝ, 0 < ε →
      (N : ℝ) * ε ^ 2 = 32 →
      ∀ med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ,
        (∀ x, MedianPairs r (fun i => frequency (x i)) (med x)) →
        selectionRisk p N (2 * r + 1) J R hfree med ε j < δ := by
  exact SparseSPIn.universal_finite_consistency p hp hp0 J R hfree j htrue hfirst δ hδ

end SparseSPInChallenge
