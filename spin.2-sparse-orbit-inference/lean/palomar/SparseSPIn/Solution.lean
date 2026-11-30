import SparseSPIn.Main

noncomputable section
open scoped BigOperators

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

end SparseSPInChallenge
