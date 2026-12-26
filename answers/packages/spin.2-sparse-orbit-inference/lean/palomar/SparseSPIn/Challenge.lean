import Mathlib

/-! Finite probability laws, rather than assumed martingale certificates. -/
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

end SparseSPInChallenge
end

noncomputable section
open scoped BigOperators Classical

namespace SparseSPInChallenge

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

end SparseSPInChallenge
end

noncomputable section
open scoped BigOperators

namespace SparseSPInChallenge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem factor_nonnegative (s : ι → ℕ) (c : Counts s) (i : ι) (j : Fin (s i)) :
    0 ≤ factor s c i j := by
  unfold factor
  positivity

theorem fiber_factor_sum (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (c : Counts s) (i : ι) :
    (∑ j : Fin (s i), factor s c i j) = s i := by
  have hd : (total s c i : ℝ) + s i ≠ 0 := by
    have : (0 : ℝ) < s i := by exact_mod_cast hs i
    positivity
  simp only [factor, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hc : (∑ j : Fin (s i), (c ⟨i, j⟩ : ℝ)) = total s c i := by
    simp [total]
  rw [hc]
  exact mul_div_cancel_right₀ (s i : ℝ) hd

theorem null_transition_total (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (h : List (Observation s)) :
    (∑ i, ∑ _j : Fin (s i), transition s q h i) = 1 := by
  sorry

theorem null_factor_mean (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (h : List (Observation s)) (c : Counts s) :
    (∑ i, ∑ j : Fin (s i), transition s q h i * factor s c i j) = 1 := by
  sorry

theorem finite_expected_wealth (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) :
    expectedWealth s q t h c w = w := by
  sorry

theorem finite_crossing_bound (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (hq0 : ∀ h i, 0 ≤ q h i)
    (a : ℝ) (ha : 0 < a) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) (hw : 0 ≤ w) :
    a * crossingProbability s q a t h c w ≤ w := by
  sorry

theorem fresh_factor (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (c : Counts s) (i : ι) (j : Fin (s i))
    (hfresh : ∀ k : Fin (s i), c ⟨i, k⟩ = 0) : factor s c i j = 1 := by
  have hi : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
  simp [factor, total, hfresh, hi]

theorem singleton_orbit_blindness (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    {N : ℕ} (x : Fin N → Observation s)
    (hdistinct : Function.Injective (fun t => (x t).1)) : pathWealth s x = 1 := by
  sorry

theorem fiber_evidence_zero (s : ℕ) (hs : 0 < s) : fiberEvidence s (fun _ => 0) = 1 := by
  sorry

theorem fiber_evidence_update (s : ℕ) (hs : 0 < s)
    (c : Fin s → ℕ) (j : Fin s) :
    fiberEvidence s (Function.update c j (c j + 1)) =
      fiberEvidence s c * ((s : ℝ) * ((c j : ℝ) + 1) / ((∑ k, (c k : ℝ)) + s)) := by
  sorry

theorem closed_evidence_update (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (c : Counts s) (x : Observation s) :
    closedEvidence s (bump s c x) = closedEvidence s c * factor s c x.1 x.2 := by
  rcases x with ⟨i, j⟩
  have hsame : (fun k => bump s c ⟨i, j⟩ ⟨i, k⟩) =
      Function.update (fun k => c ⟨i, k⟩) j (c ⟨i, j⟩ + 1) := by
    funext k
    by_cases hk : k = j
    · subst k; simp [bump]
    · simp [bump, Function.update_apply, hk]
  have hother (i' : ι) (hi : i' ≠ i) :
      (fun k => bump s c ⟨i, j⟩ ⟨i', k⟩) = (fun k => c ⟨i', k⟩) := by
    funext k
    have hne : (⟨i', k⟩ : Observation s) ≠ ⟨i, j⟩ := by
      intro hh
      exact hi (congrArg Sigma.fst hh)
    simp [bump, Function.update_of_ne hne]
  unfold closedEvidence
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i' => fiberEvidence (s i') (fun k => bump s c ⟨i, j⟩ ⟨i', k⟩))
    (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i' => fiberEvidence (s i') (fun k => c ⟨i', k⟩)) (Finset.mem_univ i)]
  rw [hsame, fiber_evidence_update (s i) (hs i)]
  have hr : (∏ i' ∈ Finset.univ.erase i,
      fiberEvidence (s i') (fun k => bump s c ⟨i, j⟩ ⟨i', k⟩)) =
      ∏ i' ∈ Finset.univ.erase i, fiberEvidence (s i') (fun k => c ⟨i', k⟩) := by
    apply Finset.prod_congr rfl
    intro i' hi
    rw [hother i' (Finset.mem_erase.mp hi).1]
  rw [hr]
  have ht : (∑ k : Fin (s i), (c ⟨i, k⟩ : ℝ)) = total s c i := by simp [total]
  simp only [factor, ht]
  ring

theorem closed_form_from_counts (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (xs : List (Observation s)) (c : Counts s) :
    runWealth s xs c (closedEvidence s c) = closedEvidence s (finalCounts s xs c) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
      simp only [runWealth, finalCounts]
      rw [← closed_evidence_update s hs]
      exact ih _

theorem closed_form_from_empty (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (xs : List (Observation s)) :
    runWealth s xs (fun _ => 0) 1 =
      closedEvidence s (finalCounts s xs (fun _ => 0)) := by
  sorry

theorem finite_rank_bound {α : Type*} [Fintype α] [DecidableEq α]
    (T : α → ℝ) (k : ℕ) :
    (Finset.univ.filter fun x => upperRank T x ≤ k).card ≤ k := by
  sorry

/-! A strictly positive all-order interaction invisible after any deletion. -/

theorem letter_zero_sum {n : ℕ} (i : Fin n) :
    (∑ a : DNA, letterContrast i a) = 0 := by
  unfold letterContrast
  split_ifs <;> norm_num [u, v, Fin.sum_univ_succ]

theorem letter_abs_one {n : ℕ} (i : Fin n) (a : DNA) :
    |letterContrast i a| = 1 := by
  unfold letterContrast u v
  split_ifs <;> norm_num

theorem contrast_abs_one {n : ℕ} (x : Word n) : |wordContrast x| = 1 := by
  simp only [wordContrast, Finset.abs_prod]
  simp [letter_abs_one]

theorem contrast_coordinate_sum {n : ℕ} (x : Word n) (j : Fin n) :
    (∑ a : DNA, wordContrast (Function.update x j a)) = 0 := by
  have hf (a : DNA) : wordContrast (Function.update x j a) =
      letterContrast j a * ∏ i ∈ Finset.univ.erase j, letterContrast i (x i) := by
    unfold wordContrast
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hij]
  simp only [hf, ← Finset.sum_mul, letter_zero_sum, zero_mul]

theorem single_deletion_uniform {n : ℕ} (η : ℝ) (x : Word n) (j : Fin n) :
    (∑ a : DNA, perturbed η (Function.update x j a)) = 4 * uniformMass n := by
  sorry

theorem every_proper_marginal_uniform {n : ℕ} (η : ℝ)
    (J : List (Fin n)) (hJ : J ≠ []) (x : Word n) :
    sumCoordinates (perturbed η) J x = (4 : ℝ) ^ J.length * uniformMass n := by
  sorry

theorem perturbed_positive {n : ℕ} (η : ℝ) (hη : |η| < 1) (x : Word n) :
    0 < perturbed η x := by
  sorry

theorem complement_contrast {n : ℕ} (hn : 0 < n) (x : Word n) :
    wordContrast (complementWord x) = -wordContrast x := by
  sorry

theorem complement_bijective (n : ℕ) : Function.Bijective (@complementWord n) := by
  apply Function.Involutive.bijective
  intro x
  funext i
  simp [complementWord, complement]

theorem perturbed_not_symmetric {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 < η) (x : Word n) :
    perturbed η (complementWord x) ≠ perturbed η x := by
  sorry

theorem perturbed_normalized {n : ℕ} (hn : 0 < n) (η : ℝ) :
    (∑ x : Word n, perturbed η x) = 1 := by
  sorry

theorem totalVariation_to_uniform {n : ℕ} (η : ℝ) (hη : 0 ≤ η) :
    totalVariation (perturbed (n := n) η) (fun _ => uniformMass n) = η / 2 := by
  sorry

theorem symmetry_distance_lower_bound {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 ≤ η) (q : Word n → ℝ)
    (hq : ∀ x, q (complementWord x) = q x) :
    η / 2 ≤ totalVariation (perturbed η) q := by
  sorry

end SparseSPInChallenge
end

noncomputable section
open scoped BigOperators Classical

namespace SparseSPInChallenge
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem iid_weight_nonnegative (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (N : ℕ) (x : Sample α N) : 0 ≤ iidWeight p N x := by
  exact Finset.prod_nonneg (fun t _ => hp (x t))

theorem iid_weight_total (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) :
    (∑ x : Sample α N, iidWeight p N x) = 1 := by
  unfold iidWeight
  rw [← Fintype.prod_sum]
  simp [hp]

theorem tensor_mean (p : α → ℝ) (N : ℕ) (f : Fin N → α → ℝ) :
    iidMean p N (fun x => ∏ t, f t (x t)) = ∏ t, ∑ a, p a * f t a := by
  unfold iidMean iidWeight
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t a => p a * f t a)).symm

theorem mean_constant (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) (c : ℝ) :
    iidMean p N (fun _ => c) = c := by
  unfold iidMean
  rw [← Finset.sum_mul, iid_weight_total p hp, one_mul]

theorem mean_add (p : α → ℝ) (N : ℕ) (f g : Sample α N → ℝ) :
    iidMean p N (fun x => f x + g x) = iidMean p N f + iidMean p N g := by
  simp [iidMean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p : α → ℝ) (N : ℕ) (f g : Sample α N → ℝ) :
    iidMean p N (fun x => f x - g x) = iidMean p N f - iidMean p N g := by
  simp [iidMean, mul_sub, Finset.sum_sub_distrib]

theorem mean_scale (p : α → ℝ) (N : ℕ) (c : ℝ) (f : Sample α N → ℝ) :
    iidMean p N (fun x => c * f x) = c * iidMean p N f := by
  simp only [iidMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mean_div (p : α → ℝ) (N : ℕ) (f : Sample α N → ℝ) (c : ℝ) :
    iidMean p N (fun x => f x / c) = iidMean p N f / c := by
  simp only [iidMean, mul_div_assoc, Finset.sum_div]

theorem mean_sum {β : Type*} [Fintype β] (p : α → ℝ) (N : ℕ)
    (f : β → Sample α N → ℝ) :
    iidMean p N (fun x => ∑ b, f b x) = ∑ b, iidMean p N (f b) := by
  simp only [iidMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_coordinate (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (i : Fin N) (f : α → ℝ) :
    iidMean p N (fun x => f (x i)) = ∑ a, p a * f a := by
  let F : Fin N → α → ℝ := fun t a => if t = i then f a else 1
  have hx (x : Sample α N) : (∏ t, F t (x t)) = f (x i) := by simp [F]
  have hs (t : Fin N) : (∑ a, p a * F t a) =
      if t = i then (∑ a, p a * f a) else 1 := by
    by_cases ht : t = i <;> simp [F, ht, hp]
  have h := tensor_mean p N F
  simp_rw [hx, hs] at h
  simpa using h

theorem mean_two_coordinates (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (i j : Fin N) (hij : i ≠ j) (f g : α → ℝ) :
    iidMean p N (fun x => f (x i) * g (x j)) =
      (∑ a, p a * f a) * (∑ a, p a * g a) := by
  let F : Fin N → α → ℝ := fun t a =>
    (if t = i then f a else 1) * (if t = j then g a else 1)
  have hx (x : Sample α N) : (∏ t, F t (x t)) = f (x i) * g (x j) := by
    simp only [F, Finset.prod_mul_distrib]
    simp
  have hs (t : Fin N) : (∑ a, p a * F t a) =
      (if t = i then (∑ a, p a * f a) else 1) *
      (if t = j then (∑ a, p a * g a) else 1) := by
    by_cases hi : t = i
    · subst t; simp [F, hij]
    · by_cases hj : t = j
      · subst t; simp [F, hi]
      · simp [F, hi, hj, hp]
  have h := tensor_mean p N F
  simp_rw [hx, hs] at h
  simp only [Finset.prod_mul_distrib] at h
  simpa using h

theorem count_mean (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) (a : α) :
    iidMean p N (fun x => rawCount x a) = N * p a := by
  unfold rawCount
  rw [mean_sum]
  have ht (t : Fin N) : iidMean p N (fun x => if x t = a then 1 else 0) = p a := by
    rw [mean_coordinate p hp N t (fun z : α => if z = a then 1 else 0)]
    simp [mul_ite]
  simp [ht]

theorem count_square_mean (p : α → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) (a : α) :
    iidMean p N (fun x => (rawCount x a) ^ 2) =
      (N : ℝ) * p a + (N : ℝ) * ((N : ℝ) - 1) * (p a) ^ 2 := by
  have hx (x : Sample α N) : (rawCount x a) ^ 2 =
      ∑ i, ∑ j, (if x i = a then (1 : ℝ) else 0) *
        (if x j = a then (1 : ℝ) else 0) := by
    simp only [rawCount, pow_two, Finset.sum_mul_sum]
  have hc (i j : Fin N) : iidMean p N (fun x =>
      (if x i = a then (1 : ℝ) else 0) * (if x j = a then (1 : ℝ) else 0)) =
      (p a) ^ 2 + (if i = j then p a - (p a) ^ 2 else 0) := by
    by_cases hij : i = j
    · subst j
      have hb (x : Sample α N) :
          (if x i = a then (1 : ℝ) else 0) * (if x i = a then (1 : ℝ) else 0) =
            if x i = a then 1 else 0 := by split_ifs <;> ring
      simp_rw [hb]
      rw [mean_coordinate p hp N i (fun z : α => if z = a then 1 else 0)]
      simp [mul_ite]
    · rw [mean_two_coordinates p hp N i j hij
        (fun z : α => if z = a then 1 else 0) (fun z : α => if z = a then 1 else 0)]
      simp [mul_ite, hij, pow_two]
  simp_rw [hx, mean_sum, hc]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem coordinate_square_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) (a : α) :
    iidMean p N (fun x => (frequency x a - p a) ^ 2) =
      (p a - (p a) ^ 2) / N := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have he (x : Sample α N) : (frequency x a - p a) ^ 2 =
      (rawCount x a) ^ 2 / (N : ℝ) ^ 2 -
        (2 * p a) * (rawCount x a / N) + (p a) ^ 2 := by
    unfold frequency
    ring
  simp_rw [he]
  rw [mean_add, mean_sub, mean_div, mean_scale, mean_div,
    mean_constant p hp, count_mean p hp, count_square_mean p hp]
  field_simp [hn]
  ring

theorem exact_empirical_second_moment (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) :
    iidMean p N (empiricalLoss p) = (1 - ∑ a, (p a) ^ 2) / N := by
  sorry

theorem empirical_second_moment_bound (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) :
    iidMean p N (empiricalLoss p) ≤ 1 / N := by
  sorry

theorem pair_error_control (p : α → ℝ) {N : ℕ} (x : Sample α N) (a b : α) :
    ((frequency x a - frequency x b) - (p a - p b)) ^ 2 ≤
      2 * empiricalLoss p x := by
  sorry

theorem block_risk_nonnegative (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (N : ℕ) (ε : ℝ) : 0 ≤ blockRisk p N ε := by
  classical
  unfold blockRisk iidMean
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (iid_weight_nonnegative p hp0 N x) (by dsimp only; split_ifs <;> norm_num)

theorem calibrated_block_failure (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2) :
    blockRisk p N ε ≤ 1 / 16 := by
  sorry

end SparseSPInChallenge
end

noncomputable section
open scoped BigOperators Classical

namespace SparseSPInChallenge
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem event_mass_nonnegative (q : α → ℝ) (hq0 : ∀ a, 0 ≤ q a)
    (Bad : α → Prop) : 0 ≤ eventMass q Bad := by
  classical
  unfold eventMass
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (hq0 a) (by split_ifs <;> norm_num)

theorem subset_event_probability (q : α → ℝ) (hq : ∑ a, q a = 1)
    (Bad : α → Prop) (B : ℕ) (S : Finset (Fin B)) :
    iidMean q B (fun x => ∏ i ∈ S, if Bad (x i) then (1 : ℝ) else 0) =
      (eventMass q Bad) ^ S.card := by
  classical
  let f : Fin B → α → ℝ := fun i a =>
    if i ∈ S then (if Bad a then 1 else 0) else 1
  have hx (x : Sample α B) :
      (∏ i, f i (x i)) = ∏ i ∈ S, if Bad (x i) then (1 : ℝ) else 0 := by
    simp only [f, Fintype.prod_ite_mem]
  have hs (i : Fin B) : (∑ a, q a * f i a) =
      if i ∈ S then eventMass q Bad else 1 := by
    by_cases hi : i ∈ S <;> simp [f, hi, eventMass, hq]
  have h := tensor_mean q B f
  simp_rw [hx, hs] at h
  simpa only [Fintype.prod_ite_mem, Finset.prod_const] using h

theorem many_bad_union_bound (q : α → ℝ) (hq : ∑ a, q a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (Bad : α → Prop) (B k : ℕ) :
    manyBadRisk q Bad B k ≤ (B.choose k : ℝ) * (eventMass q Bad) ^ k := by
  classical
  let subsets := (Finset.univ : Finset (Fin B)).powersetCard k
  let a : Finset (Fin B) → Sample α B → ℝ :=
    fun S x => ∏ i ∈ S, if Bad (x i) then (1 : ℝ) else 0
  have ha (S : Finset (Fin B)) (x : Sample α B) : 0 ≤ a S x := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> norm_num
  have hpoint (x : Sample α B) :
      (if k ≤ eventCount Bad x then (1 : ℝ) else 0) ≤ ∑ S ∈ subsets, a S x := by
    split_ifs with hx
    · obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hx
      have hmem : S ∈ subsets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      have hall : a S x = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        exact if_pos ((Finset.mem_filter.mp (hS hi)).2)
      calc
        (1 : ℝ) = a S x := hall.symm
        _ ≤ ∑ T ∈ subsets, a T x := Finset.single_le_sum (fun T _ => ha T x) hmem
    · exact Finset.sum_nonneg (fun S _ => ha S x)
  calc
    manyBadRisk q Bad B k ≤ iidMean q B (fun x => ∑ S ∈ subsets, a S x) := by
      unfold manyBadRisk iidMean
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hpoint x) (iid_weight_nonnegative q hq0 B x)
    _ = ∑ S ∈ subsets, iidMean q B (a S) := by
      simp only [iidMean, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ S ∈ subsets, (eventMass q Bad) ^ k := by
      apply Finset.sum_congr rfl
      intro S hS
      have hcard := (Finset.mem_powersetCard.mp hS).2
      simpa only [a, hcard] using subset_event_probability q hq Bad B S
    _ = (B.choose k : ℝ) * (eventMass q Bad) ^ k := by
      simp [subsets]

theorem calibrated_majority_failure (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2) (r : ℕ) :
    manyBadRisk (iidWeight p N) (PairBad p ε) (2 * r + 1) (r + 1) ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  sorry

end SparseSPInChallenge
end

noncomputable section
open scoped BigOperators Classical

namespace SparseSPInChallenge
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem median_accuracy (r : ℕ) (v : Fin (2 * r + 1) → ℝ)
    (θ ε m : ℝ) (Good : Fin (2 * r + 1) → Prop)
    (hmedian : IsMedian r v m)
    (hbad : (Finset.univ.filter fun i => ¬ Good i).card ≤ r)
    (hgood : ∀ i, Good i → |v i - θ| ≤ ε) : |m - θ| ≤ ε := by
  classical
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * r + 1)))) Good
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hmany : r < (Finset.univ.filter Good).card := by omega
  apply abs_le.mpr
  constructor
  · by_contra h
    have hm : m < θ - ε := by linarith [lt_of_not_ge h]
    have hs : Finset.univ.filter Good ⊆ Finset.univ.filter (fun i => m < v i) := by
      intro i hi
      have hg := (abs_le.mp (hgood i (Finset.mem_filter.mp hi).2)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hle := le_trans (Finset.card_le_card hs) hmedian.2
    omega
  · by_contra h
    have hm : θ + ε < m := by linarith [lt_of_not_ge h]
    have hs : Finset.univ.filter Good ⊆ Finset.univ.filter (fun i => v i < m) := by
      intro i hi
      have hg := (abs_le.mp (hgood i (Finset.mem_filter.mp hi).2)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hle := le_trans (Finset.card_le_card hs) hmedian.1
    omega

theorem pair_median_accuracy (p : α → ℝ) (N r : ℕ) (ε : ℝ)
    (x : Sample (Sample α N) (2 * r + 1)) (med : α → α → ℝ)
    (hm : MedianPairs r (fun i => frequency (x i)) med)
    (hbad : eventCount (PairBad p ε) x ≤ r) : PairClose p med ε := by
  sorry

theorem true_class_accepted (p : α → ℝ) (R : α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ)
    (hclose : PairClose p med ε) (htrue : SymmetricFor R p) : Accepted R med ε := by
  intro a b hab
  have h := hclose a b
  simpa only [htrue a b hab, sub_self, sub_zero] using h

theorem separated_class_rejected (p : α → ℝ) (R : α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (hgap : ∃ a b, R a b ∧ 2 * ε < |p a - p b|) : ¬ Accepted R med ε := by
  obtain ⟨a, b, hab, hgap⟩ := hgap
  intro haccept
  have hc := hclose a b
  have ha := haccept a b hab
  have ht : |p a - p b| ≤ |med a b - (p a - p b)| + |med a b| := by
    calc
      |p a - p b| = |med a b - (med a b - (p a - p b))| := by congr 1; ring
      _ ≤ |med a b| + |med a b - (p a - p b)| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

theorem first_accepted_mem (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ) (h : ∃ j, Accepted (R j) med ε) :
    Accepted (R (firstAccepted J R med ε h)) med ε := by
  classical
  unfold firstAccepted
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun j : Fin (J + 1) => Accepted (R j) med ε))
    (by obtain ⟨j, hj⟩ := h
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩))).2

theorem first_accepted_le (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ) (h : ∃ j, Accepted (R j) med ε)
    (j : Fin (J + 1)) (hj : Accepted (R j) med ε) :
    firstAccepted J R med ε h ≤ j := by
  classical
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

theorem selector_no_overfit (p : α → ℝ) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p) :
    selectClass J R hfree med ε ≤ j := by
  sorry

theorem selector_exact (p : α → ℝ) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b|) :
    selectClass J R hfree med ε = j := by
  sorry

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
  sorry

theorem calibrated_overfit_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p) :
    overfitRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  sorry

theorem integer_rejection_equivalence (D : ℝ) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 ≤ ε) (hcal : (N : ℝ) * ε ^ 2 = 32) :
    ε < |D / N| ↔ 32 * (N : ℝ) < D ^ 2 := by
  sorry

theorem squared_gap_sufficient (d ε : ℝ) (N : ℕ) (hN : 0 < N)
    (hε : 0 ≤ ε) (hcal : (N : ℝ) * ε ^ 2 = 32)
    (hgap : 128 < (N : ℝ) * d ^ 2) : 2 * ε < |d| := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra h
  have hh : |d| ≤ 2 * ε := le_of_not_gt h
  have hs : d ^ 2 ≤ 4 * ε ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg d) (by linarith : 0 ≤ 2 * ε)).mpr hh
    nlinarith [sq_abs d]
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hn)
  nlinarith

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
  sorry

end SparseSPInChallenge
end

noncomputable section
open scoped BigOperators Classical

namespace SparseSPInChallenge
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem majority_bound_geometric (r : ℕ) :
    ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) ≤
      (1 / 4 : ℝ) ^ r / 16 := by
  sorry

theorem finite_symmetry_separation {β : Type*} [DecidableEq β]
    (p : α → ℝ) (R : β → α → α → Prop) (S : Finset β)
    (hfalse : ∀ i ∈ S, ¬ SymmetricFor (R i) p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, ∃ a b, R i a b ∧ 2 * δ < |p a - p b| := by
  classical
  revert hfalse
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨1, by norm_num, by simp⟩
  | @insert i S hi ih =>
    intro hfalse
    have hi_false := hfalse i (Finset.mem_insert_self _ _)
    change ¬ (∀ a b, R i a b → p a = p b) at hi_false
    obtain ⟨a, ha⟩ := not_forall.mp hi_false
    obtain ⟨b, hb⟩ := not_forall.mp ha
    have hab : R i a b ∧ p a ≠ p b := not_imp.mp hb
    have hgap : 0 < |p a - p b| := abs_pos.mpr (sub_ne_zero.mpr hab.2)
    obtain ⟨δ, hδ, hS⟩ := ih (fun j hj => hfalse j (Finset.mem_insert_of_mem hj))
    refine ⟨min δ (|p a - p b| / 4), lt_min hδ (by positivity), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨a, b, hab.1, ?_⟩
      have hle := min_le_right δ (|p a - p b| / 4)
      linarith
    · obtain ⟨c, d, hcd, hgapcd⟩ := hS j hj
      exact ⟨c, d, hcd, lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (min_le_left δ _) (by norm_num)) hgapcd⟩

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
  sorry

end SparseSPInChallenge
end
