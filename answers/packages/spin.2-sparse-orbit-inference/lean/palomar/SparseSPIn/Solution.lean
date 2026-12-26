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
  have hi (i : ι) : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
  simp only [transition, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  convert hq h using 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hi i]

theorem null_factor_mean (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (h : List (Observation s)) (c : Counts s) :
    (∑ i, ∑ j : Fin (s i), transition s q h i * factor s c i j) = 1 := by
  simp only [← Finset.mul_sum]
  simp only [fiber_factor_sum s hs]
  convert hq h using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold transition
  have hi : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
  exact div_mul_cancel₀ (q h i) hi

theorem finite_expected_wealth (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) :
    expectedWealth s q t h c w = w := by
  induction t generalizing h c w with
  | zero => rfl
  | succ t ih =>
      simp only [expectedWealth, ih]
      calc
        (∑ i, ∑ j : Fin (s i), transition s q h i * (w * factor s c i j)) =
            w * (∑ i, ∑ j : Fin (s i), transition s q h i * factor s c i j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = w := by rw [null_factor_mean s hs q hq]; ring

theorem finite_crossing_bound (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (q : List (Observation s) → ι → ℝ)
    (hq : ∀ h, ∑ i, q h i = 1) (hq0 : ∀ h i, 0 ≤ q h i)
    (a : ℝ) (ha : 0 < a) (t : ℕ)
    (h : List (Observation s)) (c : Counts s) (w : ℝ) (hw : 0 ≤ w) :
    a * crossingProbability s q a t h c w ≤ w := by
  induction t generalizing h c w with
  | zero =>
      simp only [crossingProbability]
      split_ifs with ht
      · simpa using ht
      · simpa using hw
  | succ t ih =>
      simp only [crossingProbability]
      split_ifs with ht
      · simpa using ht
      · calc
          a * (∑ i, ∑ j : Fin (s i), transition s q h i *
              crossingProbability s q a t (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
                (w * factor s c i j)) ≤
              ∑ i, ∑ j : Fin (s i), transition s q h i * (w * factor s c i j) := by
            simp only [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            have hp : 0 ≤ transition s q h i := div_nonneg (hq0 h i) (Nat.cast_nonneg _)
            have hz := ih (⟨i, j⟩ :: h) (bump s c ⟨i, j⟩)
              (w * factor s c i j) (mul_nonneg hw (factor_nonnegative s c i j))
            nlinarith [mul_le_mul_of_nonneg_left hz hp]
          _ = w := by
            have he := finite_expected_wealth s hs q hq 1 h c w
            simpa only [expectedWealth] using he

theorem fresh_factor (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (c : Counts s) (i : ι) (j : Fin (s i))
    (hfresh : ∀ k : Fin (s i), c ⟨i, k⟩ = 0) : factor s c i j = 1 := by
  have hi : (s i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs i))
  simp [factor, total, hfresh, hi]

theorem singleton_orbit_blindness (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    {N : ℕ} (x : Fin N → Observation s)
    (hdistinct : Function.Injective (fun t => (x t).1)) : pathWealth s x = 1 := by
  unfold pathWealth
  apply Finset.prod_eq_one
  intro t _
  apply fresh_factor s hs
  intro j
  unfold pastCounts
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hkt, hx⟩ := (Finset.mem_filter.mp hk).2
  have hc := congrArg (fun z : Observation s => z.1) hx
  have he : k = t := hdistinct hc
  subst k
  exact (lt_irrefl t.val) hkt

theorem fiber_evidence_zero (s : ℕ) (hs : 0 < s) : fiberEvidence s (fun _ => 0) = 1 := by
  simp [fiberEvidence, Nat.factorial_ne_zero]

theorem fiber_evidence_update (s : ℕ) (hs : 0 < s)
    (c : Fin s → ℕ) (j : Fin s) :
    fiberEvidence s (Function.update c j (c j + 1)) =
      fiberEvidence s c * ((s : ℝ) * ((c j : ℝ) + 1) / ((∑ k, (c k : ℝ)) + s)) := by
  have hsum : (∑ k, Function.update c j (c j + 1) k) = (∑ k, c k) + 1 := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
    simp only [Finset.sdiff_singleton_eq_erase]
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)]
    omega
  have hprod : (∏ k, (Function.update c j (c j + 1) k).factorial) =
      (c j + 1) * ∏ k, (c k).factorial := by
    have he : (fun k => (Function.update c j (c j + 1) k).factorial) =
        Function.update (fun k => (c k).factorial) j (c j + 1).factorial := by
      funext k
      by_cases hk : k = j <;> simp [hk]
    rw [he, Finset.prod_update_of_mem (Finset.mem_univ j)]
    simp only [Finset.sdiff_singleton_eq_erase]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (c k).factorial)
      (Finset.mem_univ j), Nat.factorial_succ]
    ring
  let N := ∑ k, c k
  have harith : N + 1 + s - 1 = (N + s - 1) + 1 := by omega
  have hsucc : N + s - 1 + 1 = N + s := by omega
  have hden : ((N + s - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (N + s - 1)
  have hNs : (N : ℝ) + s ≠ 0 := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hcast : (∑ k, (c k : ℝ)) = N := by simp [N]
  unfold fiberEvidence
  rw [hsum, hprod]
  change ((s ^ (N + 1) * (s - 1).factorial * ((c j + 1) * ∏ k, (c k).factorial) : ℕ) : ℝ) /
      ((N + 1 + s - 1).factorial : ℝ) = _
  rw [harith, Nat.factorial_succ, hsucc, hcast, pow_succ]
  change _ = ((s ^ N * (s - 1).factorial * ∏ k, (c k).factorial : ℕ) : ℝ) /
    ((N + s - 1).factorial : ℝ) * ((s : ℝ) * ((c j : ℝ) + 1) / ((N : ℝ) + s))
  push_cast
  field_simp [hden, hNs]
  <;> ring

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
  have hz : closedEvidence s (fun _ => 0) = 1 := by
    unfold closedEvidence
    apply Finset.prod_eq_one
    intro i _
    exact fiber_evidence_zero (s i) (hs i)
  rw [← hz]
  exact closed_form_from_counts s hs xs _

theorem finite_rank_bound {α : Type*} [Fintype α] [DecidableEq α]
    (T : α → ℝ) (k : ℕ) :
    (Finset.univ.filter fun x => upperRank T x ≤ k).card ≤ k := by
  let S := Finset.univ.filter fun x => upperRank T x ≤ k
  change S.card ≤ k
  by_cases he : S = ∅
  · simp [he]
  have hn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image T hn
  have hsub : S ⊆ Finset.univ.filter (fun y => T x ≤ T y) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hmin y hy⟩
  have hcard := Finset.card_le_card hsub
  have hk := (Finset.mem_filter.mp hx).2
  exact le_trans hcard hk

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
  simp only [perturbed, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, contrast_coordinate_sum]
  ring

theorem every_proper_marginal_uniform {n : ℕ} (η : ℝ)
    (J : List (Fin n)) (hJ : J ≠ []) (x : Word n) :
    sumCoordinates (perturbed η) J x = (4 : ℝ) ^ J.length * uniformMass n := by
  revert hJ x
  induction J with
  | nil =>
      intro hJ x
      exact False.elim (hJ rfl)
  | cons j J ih =>
      intro hJ x
      cases J with
      | nil => simpa [sumCoordinates] using single_deletion_uniform η x j
      | cons k K =>
          rw [sumCoordinates]
          have hne : k :: K ≠ [] := List.cons_ne_nil _ _
          simp_rw [ih hne]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, List.length_cons, pow_succ]
          ring

theorem perturbed_positive {n : ℕ} (η : ℝ) (hη : |η| < 1) (x : Word n) :
    0 < perturbed η x := by
  have hb : 0 < uniformMass n := by
    unfold uniformMass
    exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hc := contrast_abs_one x
  have hm : |η * wordContrast x| < 1 := by simpa [abs_mul, hc] using hη
  have hlo := (abs_lt.mp hm).1
  unfold perturbed
  exact mul_pos hb (by linarith)

theorem complement_contrast {n : ℕ} (hn : 0 < n) (x : Word n) :
    wordContrast (complementWord x) = -wordContrast x := by
  let z : Fin n := ⟨0, hn⟩
  have hu (a : DNA) : u (complement a) = -u a := by
    fin_cases a <;> norm_num [u, complement, Fin.rev]
  have hv (a : DNA) : v (complement a) = v a := by
    fin_cases a <;> norm_num [v, complement, Fin.rev]
  unfold wordContrast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => letterContrast i (x i))
    (Finset.mem_univ z)]
  have hzero : letterContrast z (complementWord x z) = -letterContrast z (x z) := by
    simpa [letterContrast, z, complementWord] using hu (x z)
  rw [hzero]
  have hrest : (∏ i ∈ Finset.univ.erase z, letterContrast i (complementWord x i)) =
      ∏ i ∈ Finset.univ.erase z, letterContrast i (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
    have hi0 : i.val ≠ 0 := by
      intro hh
      apply hiz
      exact Fin.ext hh
    simp [letterContrast, hi0, complementWord, hv]
  rw [hrest]
  ring

theorem complement_bijective (n : ℕ) : Function.Bijective (@complementWord n) := by
  apply Function.Involutive.bijective
  intro x
  funext i
  simp [complementWord, complement]

theorem perturbed_not_symmetric {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 < η) (x : Word n) :
    perturbed η (complementWord x) ≠ perturbed η x := by
  have hb : uniformMass n ≠ 0 := by
    unfold uniformMass
    exact one_div_ne_zero (by exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0))
  have hh : wordContrast x ≠ 0 := by
    intro he
    have := contrast_abs_one x
    simp [he] at this
  intro he
  simp only [perturbed, complement_contrast hn] at he
  have hz : uniformMass n * η * wordContrast x = 0 := by nlinarith [he]
  exact (mul_ne_zero (mul_ne_zero hb (ne_of_gt hη)) hh) hz

theorem perturbed_normalized {n : ℕ} (hn : 0 < n) (η : ℝ) :
    (∑ x : Word n, perturbed η x) = 1 := by
  have hc : (∑ x : Word n, wordContrast x) = 0 := by
    have he := (complement_bijective n).sum_comp (@wordContrast n)
    simp_rw [complement_contrast hn] at he
    rw [Finset.sum_neg_distrib] at he
    linarith
  have hcard : (Fintype.card (Word n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0)
  simp only [perturbed, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, hc, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, uniformMass]
  exact one_div_mul_cancel hcard

theorem totalVariation_to_uniform {n : ℕ} (η : ℝ) (hη : 0 ≤ η) :
    totalVariation (perturbed (n := n) η) (fun _ => uniformMass n) = η / 2 := by
  have hb : 0 ≤ uniformMass n := by unfold uniformMass; positivity
  have hx (x : Word n) : |perturbed η x - uniformMass n| = uniformMass n * η := by
    have he : perturbed η x - uniformMass n = uniformMass n * η * wordContrast x := by
      unfold perturbed
      ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hη, contrast_abs_one]
    ring
  have hc : (Fintype.card (Word n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0)
  simp only [totalVariation, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold uniformMass
  field_simp [hc]

theorem symmetry_distance_lower_bound {n : ℕ} (hn : 0 < n)
    (η : ℝ) (hη : 0 ≤ η) (q : Word n → ℝ)
    (hq : ∀ x, q (complementWord x) = q x) :
    η / 2 ≤ totalVariation (perturbed η) q := by
  have hb : 0 ≤ uniformMass n := by unfold uniformMass; positivity
  have hp (x : Word n) :
      2 * uniformMass n * η ≤
        |perturbed η x - q x| + |perturbed η (complementWord x) - q (complementWord x)| := by
    have hd : |perturbed η x - perturbed η (complementWord x)| = 2 * uniformMass n * η := by
      have he : perturbed η x - perturbed η (complementWord x) =
          2 * uniformMass n * η * wordContrast x := by
        simp only [perturbed, complement_contrast hn]
        ring
      rw [he, abs_mul, abs_of_nonneg (by positivity), contrast_abs_one]
      ring
    rw [← hd, hq]
    convert abs_sub_le (perturbed η x) (q x) (perturbed η (complementWord x)) using 1
    rw [abs_sub_comm (q x)]
  have hsum := Finset.sum_le_sum (fun (x : Word n) (_ : x ∈ Finset.univ) => hp x)
  rw [Finset.sum_add_distrib] at hsum
  have he := (complement_bijective n).sum_comp
    (fun x : Word n => |perturbed η x - q x|)
  rw [he] at hsum
  have hc : (Fintype.card (Word n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Word n) ≠ 0)
  have hl : (∑ _x : Word n, 2 * uniformMass n * η) = 2 * η := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformMass]
    field_simp [hc]
  rw [hl] at hsum
  unfold totalVariation
  linarith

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
  unfold empiricalLoss
  rw [mean_sum]
  simp_rw [coordinate_square_error p hp N hN]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp]

theorem empirical_second_moment_bound (p : α → ℝ) (hp : ∑ a, p a = 1)
    (N : ℕ) (hN : 0 < N) :
    iidMean p N (empiricalLoss p) ≤ 1 / N := by
  rw [exact_empirical_second_moment p hp N hN]
  have hs : 0 ≤ ∑ a, (p a) ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  apply div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem pair_error_control (p : α → ℝ) {N : ℕ} (x : Sample α N) (a b : α) :
    ((frequency x a - frequency x b) - (p a - p b)) ^ 2 ≤
      2 * empiricalLoss p x := by
  let e : α → ℝ := fun z => frequency x z - p z
  by_cases hab : a = b
  · subst b
    have hs : 0 ≤ empiricalLoss p x := Finset.sum_nonneg (fun z _ => sq_nonneg _)
    simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs
  · have hsum : (e a) ^ 2 + (e b) ^ 2 ≤ ∑ z, (e z) ^ 2 := by
      calc
        (e a) ^ 2 + (e b) ^ 2 = ∑ z ∈ ({a, b} : Finset α), (e z) ^ 2 := by simp [hab]
        _ ≤ ∑ z, (e z) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hdiff := sq_nonneg (e a + e b)
    have he : (frequency x a - frequency x b) - (p a - p b) = e a - e b := by
      dsimp [e]
      ring
    rw [he]
    change (e a - e b) ^ 2 ≤ 2 * ∑ z, (e z) ^ 2
    nlinarith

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
  classical
  have hpoint (x : Sample α N) :
      ε ^ 2 * (if PairBad p ε x then (1 : ℝ) else 0) ≤ 2 * empiricalLoss p x := by
    split_ifs with hbad
    · obtain ⟨a, b, hab⟩ := hbad
      have hc := pair_error_control p x a b
      have hs : ε ^ 2 < ((frequency x a - frequency x b) - (p a - p b)) ^ 2 := by
        simpa only [sq_abs] using (sq_lt_sq₀ (le_of_lt hε)
          (abs_nonneg ((frequency x a - frequency x b) - (p a - p b)))).mpr hab
      simpa using le_trans (le_of_lt hs) hc
    · have hl : 0 ≤ empiricalLoss p x := Finset.sum_nonneg (fun a _ => sq_nonneg _)
      simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl
  have he : ε ^ 2 * blockRisk p N ε ≤ 2 * iidMean p N (empiricalLoss p) := by
    unfold blockRisk iidMean
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := mul_le_mul_of_nonneg_left (hpoint x) (iid_weight_nonnegative p hp0 N x)
    nlinarith
  have hl := empirical_second_moment_bound p hp N hN
  have hr := block_risk_nonnegative p hp0 N ε
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hmul : (N : ℝ) * (ε ^ 2 * blockRisk p N ε) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (le_trans he (mul_le_mul_of_nonneg_left hl (by norm_num))) (le_of_lt hn)
    have hid : (N : ℝ) * (2 * (1 / (N : ℝ))) = 2 := by field_simp [ne_of_gt hn]
    rw [hid] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_right hcal hr]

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
  classical
  have hmass : eventMass (iidWeight p N) (PairBad p ε) = blockRisk p N ε := rfl
  have h := many_bad_union_bound (iidWeight p N) (iid_weight_total p hp N)
    (iid_weight_nonnegative p hp0 N) (PairBad p ε) (2 * r + 1) (r + 1)
  rw [hmass] at h
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (block_risk_nonnegative p hp0 N ε)
    (calibrated_block_failure p hp hp0 N hN ε hε hcal) _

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
  classical
  intro a b
  apply median_accuracy r (fun i => frequency (x i) a - frequency (x i) b)
    (p a - p b) ε (med a b) (fun i => ¬ PairBad p ε (x i)) (hm a b)
  · simpa only [not_not, eventCount] using hbad
  · intro i hi
    exact le_of_not_gt (fun h => hi ⟨a, b, h⟩)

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
  exact first_accepted_le J R med ε _ j (true_class_accepted p (R j) med ε hclose htrue)

theorem selector_exact (p : α → ℝ) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b|) :
    selectClass J R hfree med ε = j := by
  have hle := selector_no_overfit p J R hfree med ε hclose j htrue
  apply le_antisymm hle
  by_contra h
  have hlt : selectClass J R hfree med ε < j := lt_of_not_ge h
  have hr := separated_class_rejected p (R (selectClass J R hfree med ε)) med ε
    hclose (hgap _ hlt)
  exact hr (first_accepted_mem J R med ε _)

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
  classical
  have hpoint (x : Sample (Sample α N) (2 * r + 1)) :
      (if selectClass J R hfree (med x) ε ≠ j then (1 : ℝ) else 0) ≤
        if r + 1 ≤ eventCount (PairBad p ε) x then 1 else 0 := by
    by_cases hbad : r + 1 ≤ eventCount (PairBad p ε) x
    · simp only [if_pos hbad]
      split_ifs <;> norm_num
    · have hsmall : eventCount (PairBad p ε) x ≤ r := by omega
      have hc := pair_median_accuracy p N r ε x (med x) (hm x) hsmall
      have hs := selector_exact p J R hfree (med x) ε hc j htrue hgap
      simp [hs, hbad]
  calc
    selectionRisk p N (2 * r + 1) J R hfree med ε j ≤
        manyBadRisk (iidWeight p N) (PairBad p ε) (2 * r + 1) (r + 1) := by
      unfold selectionRisk manyBadRisk iidMean
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hpoint x)
        (iid_weight_nonnegative (iidWeight p N) (iid_weight_nonnegative p hp0 N) _ x)
    _ ≤ _ := calibrated_majority_failure p hp hp0 N hN ε hε hcal r

theorem calibrated_overfit_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p) :
    overfitRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  classical
  have hpoint (x : Sample (Sample α N) (2 * r + 1)) :
      (if j < selectClass J R hfree (med x) ε then (1 : ℝ) else 0) ≤
        if r + 1 ≤ eventCount (PairBad p ε) x then 1 else 0 := by
    by_cases hbad : r + 1 ≤ eventCount (PairBad p ε) x
    · simp only [if_pos hbad]
      split_ifs <;> norm_num
    · have hsmall : eventCount (PairBad p ε) x ≤ r := by omega
      have hc := pair_median_accuracy p N r ε x (med x) (hm x) hsmall
      have hs := selector_no_overfit p J R hfree (med x) ε hc j htrue
      simp [not_lt.mpr hs, hbad]
  calc
    overfitRisk p N (2 * r + 1) J R hfree med ε j ≤
        manyBadRisk (iidWeight p N) (PairBad p ε) (2 * r + 1) (r + 1) := by
      unfold overfitRisk manyBadRisk iidMean
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hpoint x)
        (iid_weight_nonnegative (iidWeight p N) (iid_weight_nonnegative p hp0 N) _ x)
    _ ≤ _ := calibrated_majority_failure p hp hp0 N hN ε hε hcal r

theorem integer_rejection_equivalence (D : ℝ) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 ≤ ε) (hcal : (N : ℝ) * ε ^ 2 = 32) :
    ε < |D / N| ↔ 32 * (N : ℝ) < D ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := ne_of_gt hn
  have hscale : (N : ℝ) ^ 2 * ε ^ 2 = 32 * (N : ℝ) := by
    calc
      (N : ℝ) ^ 2 * ε ^ 2 = (N : ℝ) * ((N : ℝ) * ε ^ 2) := by ring
      _ = (N : ℝ) * 32 := by rw [hcal]
      _ = 32 * (N : ℝ) := by ring
  have hs : ε < |D / N| ↔ ε ^ 2 < (D / N) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ hε (abs_nonneg (D / N))).symm
  rw [hs]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_left h (sq_pos_of_pos hn)
    have he : (N : ℝ) ^ 2 * (D / N) ^ 2 = D ^ 2 := by field_simp [hn0]
    simpa only [he, hscale] using hm
  · intro h
    by_contra hnot
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (sq_nonneg (N : ℝ))
    have he : (N : ℝ) ^ 2 * (D / N) ^ 2 = D ^ 2 := by field_simp [hn0]
    rw [he, hscale] at hm
    exact (not_le_of_gt h) hm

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
  apply calibrated_selector_error p hp hp0 N hN r J R hfree med hm ε hε
    (le_of_eq hcal.symm) j htrue
  intro i hi
  obtain ⟨a, b, hab, hgapab⟩ := hgap i hi
  exact ⟨a, b, hab, squared_gap_sufficient (p a - p b) ε N hN (le_of_lt hε) hcal hgapab⟩

end SparseSPInChallenge
end

noncomputable section
open scoped BigOperators Classical

namespace SparseSPInChallenge
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem majority_bound_geometric (r : ℕ) :
    ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) ≤
      (1 / 4 : ℝ) ^ r / 16 := by
  have he : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r :=
    Nat.choose_symm_of_eq_add (by omega)
  have hn : (2 * r + 1).choose (r + 1) ≤ 4 ^ r := by
    rw [he]
    exact Nat.choose_middle_le_pow r
  have hr : ((2 * r + 1).choose (r + 1) : ℝ) ≤ (4 : ℝ) ^ r := by exact_mod_cast hn
  calc
    _ ≤ (4 : ℝ) ^ r * (1 / 16 : ℝ) ^ (r + 1) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (1 / 4 : ℝ) ^ r / 16 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num [div_eq_mul_inv]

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
  classical
  obtain ⟨η, hη, hsep⟩ := finite_symmetry_separation p R
    (Finset.univ.filter fun i => i < j)
    (fun i hi => hfirst i (Finset.mem_filter.mp hi).2)
  obtain ⟨M, hM⟩ := exists_nat_gt (32 / η ^ 2)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨M + 1, K, by omega, ?_⟩
  intro N hN r hr ε hε hcal med hm
  have hNp : 0 < N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hNp
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (by omega : M ≤ N)
  have hlarge : 32 < (N : ℝ) * η ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hη)).mp (lt_of_lt_of_le hM hMN)
  have hsquare : ε ^ 2 < η ^ 2 := by
    by_contra hnot
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (le_of_lt hn)
    rw [hcal] at hm
    exact (not_le_of_gt hlarge) hm
  have hsmall : ε ≤ η := le_of_lt
    ((sq_lt_sq₀ (le_of_lt hε) (le_of_lt hη)).mp hsquare)
  have hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b| := by
    intro i hi
    obtain ⟨a, b, hab, hgapab⟩ := hsep i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    exact ⟨a, b, hab, lt_of_le_of_lt (by linarith) hgapab⟩
  have hbound := calibrated_selector_error p hp hp0 N hNp r J R hfree med hm ε hε
    (le_of_eq hcal.symm) j htrue hgap
  calc
    selectionRisk p N (2 * r + 1) J R hfree med ε j
        ≤ (1 / 4 : ℝ) ^ r / 16 := le_trans hbound (majority_bound_geometric r)
    _ ≤ (1 / 4 : ℝ) ^ r := by
      have hz : 0 ≤ (1 / 4 : ℝ) ^ r := by positivity
      linarith
    _ ≤ (1 / 4 : ℝ) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ < δ := hK

end SparseSPInChallenge
end
