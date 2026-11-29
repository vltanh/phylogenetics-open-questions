module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Linarith.Frontend
public import Lean.Elab.Tactic.Omega

@[expose] public section


open scoped BigOperators
namespace GDLCollision

/-- The one-lineage birth-death count law, with extinction mass `p` and positive
geometric tail parameter `q`. -/
noncomputable def offspring (p q : ℝ) : ℕ → ℝ
  | 0 => p
  | k + 1 => (1-p)*(1-q)*q^k

/-- Mass of total progeny `s` from `n` independent ancestral lineages. -/
noncomputable def familyMass (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | n+1, s => ∑ j ∈ Finset.range (s+1), offspring p q j * familyMass p q n (s-j)

/-- The probability mass marked by the sum of squared family sizes. -/
noncomputable def familyMoment (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, s => ∑ j ∈ Finset.range (s+1), offspring p q j *
      ((j:ℝ)^2 * familyMass p q n (s-j) + familyMoment p q n (s-j))

lemma offspring_nonneg {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (j : ℕ) : 0 ≤ offspring p q j := by
  cases j with
  | zero => exact hp
  | succ j => exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)) (pow_nonneg hq j)

lemma offspring_partial (p q : ℝ) (s : ℕ) :
    ∑ j ∈ Finset.range (s+1), offspring p q j = 1-(1-p)*q^s := by
  induction s with
  | zero => simp [offspring]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [offspring, pow_succ]
    ring1

lemma offspring_partial_le_one {p q : ℝ} (hp1 : p ≤ 1) (hq : 0 ≤ q) (s : ℕ) :
    ∑ j ∈ Finset.range (s+1), offspring p q j ≤ 1 := by
  rw [offspring_partial]
  have : 0 ≤ (1-p)*q^s := mul_nonneg (sub_nonneg.mpr hp1) (pow_nonneg hq s)
  linarith

lemma familyMass_nonneg {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (n s : ℕ) : 0 ≤ familyMass p q n s := by
  induction n generalizing s with
  | zero => simp only [familyMass]; split <;> simp
  | succ n ih =>
    simp only [familyMass]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (offspring_nonneg hp hp1 hq hq1 j) (ih _)

lemma familyMass_le_one {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (n s : ℕ) : familyMass p q n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [familyMass]; split <;> simp
  | succ n ih =>
    simp only [familyMass]
    calc
      _ ≤ ∑ j ∈ Finset.range (s+1), offspring p q j :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (offspring_nonneg hp hp1 hq hq1 j) (ih _)
      _ ≤ 1 := offspring_partial_le_one hp1 hq s

lemma familyMoment_nonneg {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (n s : ℕ) : 0 ≤ familyMoment p q n s := by
  induction n generalizing s with
  | zero => simp [familyMoment]
  | succ n ih =>
    simp only [familyMoment]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (offspring_nonneg hp hp1 hq hq1 j)
      (add_nonneg (mul_nonneg (sq_nonneg _) (familyMass_nonneg hp hp1 hq hq1 _ _)) (ih _))

lemma familyMoment_bound {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (n s : ℕ) :
    familyMoment p q n s ≤ (s:ℝ)^2 * familyMass p q n s := by
  induction n generalizing s with
  | zero => exact mul_nonneg (sq_nonneg _) (familyMass_nonneg hp hp1 hq hq1 0 s)
  | succ n ih =>
    simp only [familyMoment, familyMass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjs : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hs : ((s-j:ℕ):ℝ) = (s:ℝ)-(j:ℝ) := Nat.cast_sub hjs
    have hm := familyMass_nonneg hp hp1 hq hq1 n (s-j)
    have hb := ih (s-j)
    have hc : (j:ℝ)^2 + ((s-j:ℕ):ℝ)^2 ≤ (s:ℝ)^2 := by
      rw [hs]
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have hjle : (j:ℝ) ≤ s := by exact Nat.cast_le.mpr hjs
      nlinarith
    calc
      _ ≤ offspring p q j * ((j:ℝ)^2 * familyMass p q n (s-j) +
          ((s-j:ℕ):ℝ)^2 * familyMass p q n (s-j)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (offspring_nonneg hp hp1 hq hq1 j)
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hc hm
        have := mul_le_mul_of_nonneg_left this (offspring_nonneg hp hp1 hq hq1 j)
        nlinarith

lemma familyMass_at_zero (p q : ℝ) (n : ℕ) : familyMass p q n 0 = p^n := by
  induction n with
  | zero => simp [familyMass]
  | succ n ih => simp [familyMass, offspring, ih, pow_succ, mul_comm]

lemma familyMoment_at_zero (p q : ℝ) (n : ℕ) : familyMoment p q n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [familyMoment, offspring, ih]

lemma familyMass_one (p q : ℝ) (s : ℕ) : familyMass p q 1 s = offspring p q s := by
  simp only [familyMass]
  rw [Finset.sum_eq_single s]
  · simp
  · intro j hj hjs
    have hle : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hne : s-j ≠ 0 := by omega
    simp [hne]
  · simp

lemma familyMoment_one (p q : ℝ) (s : ℕ) :
    familyMoment p q 1 s = (s:ℝ)^2 * offspring p q s := by
  simp only [familyMoment, familyMass, add_zero]
  rw [Finset.sum_eq_single s]
  · simp [mul_comm]
  · intro j hj hjs
    have hle : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hne : s-j ≠ 0 := by omega
    simp [hne]
  · simp


end GDLCollision
