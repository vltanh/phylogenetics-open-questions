module

public import OrderedDisplays.QuartetModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Quartet

lemma sign_mul_self (i : Bool) : sign i * sign i = 1 := by cases i <;> simp [sign]

lemma sign_xor (i j : Bool) : sign (Bool.xor i j) = sign i * sign j := by
  cases i <;> cases j <;> simp [sign]

lemma spin_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) (i : Bool) : 0 ≤ spinMass z i := by
  cases i <;> simp only [spinMass,sign,Bool.false_eq_true,ite_false,ite_true] <;> linarith

lemma spin_total (z : ℝ) : ∑ i, spinMass z i = 1 := by
  simp [spinMass,sign]
  ring

lemma spin_first (z : ℝ) : ∑ i, spinMass z i * sign i = z := by
  simp [spinMass,sign]
  ring

lemma arm_total (z : Arm → ℝ) : ∑ i, armMass z i = 1 := by
  have h := Fintype.prod_sum (fun i => spinMass (z i))
  unfold armMass
  rw [← h]
  simp only [spin_total,Finset.prod_const_one]

lemma arm_nonneg {z : Arm → ℝ} (hz : ∀ i, 0 < z i ∧ z i < 1) (s : Arm → Bool) :
    0 ≤ armMass z s :=
  Finset.prod_nonneg (fun i _ => spin_nonneg (hz i).1.le (hz i).2 _)

lemma arm_first (z : Arm → ℝ) (i : Arm) : ∑ s, armMass z s * sign (s i) = z i := by
  let f (l : Arm) (b : Bool) := spinMass (z l) b * (if i = l then sign b else 1)
  have h (l : Arm) : (∑ b, f l b) = if i = l then z l else 1 := by
    by_cases hl : i = l
    · simpa only [f,hl,ite_true] using spin_first (z l)
    · simpa only [f,hl,ite_false,mul_one] using spin_total (z l)
  calc
    _ = ∑ s : Arm → Bool, ∏ l, f l (s l) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq,armMass]
    _ = _ := by rw [← Fintype.prod_sum]; simp only [h,Fintype.prod_ite_eq]

lemma arm_second (z : Arm → ℝ) (i j : Arm) :
    ∑ s, armMass z s * (sign (s i) * sign (s j)) = if i = j then 1 else z i * z j := by
  by_cases hij : i = j
  · simp only [hij,sign_mul_self,mul_one,arm_total,ite_true]
  let f (l : Arm) (b : Bool) := spinMass (z l) b *
    (if i = l then sign b else 1) * (if j = l then sign b else 1)
  have h (l : Arm) : (∑ b, f l b) = (if i = l then z l else 1) * (if j = l then z l else 1) := by
    by_cases hl : i = l
    · have hm : j ≠ l := fun e => hij (hl.trans e.symm)
      simpa only [f,hl,hm,ite_false,mul_one,ite_true] using spin_first (z l)
    by_cases hm : j = l
    · simpa only [f,hl,hm,ite_false,mul_one,one_mul,ite_true] using spin_first (z l)
    simpa only [f,hl,hm,ite_false,mul_one] using spin_total (z l)
  calc
    _ = ∑ s : Arm → Bool, ∏ l, f l (s l) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq,armMass,mul_assoc]
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp only [h,Finset.prod_mul_distrib,Fintype.prod_ite_eq,hij,ite_false]

lemma noise_split (r : Bool → ℝ) (f g : (Arm → Bool) → ℝ) (t : Bool → ℝ) :
    (∑ h : Noise, r h.1 * f h.2.1 * g h.2.2.1 * t h.2.2.2) =
    (∑ x, r x) * (∑ x, f x) * (∑ x, g x) * (∑ x, t x) := by
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]

namespace Tripod

variable (A : Tripod) (j : Arm)

lemma expectation (f : Pattern → ℝ) :
    (∑ x, A.column j x * f x) = ∑ h, A.weight j h * f (sample j h) := by
  simp only [column,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [atom,mul_ite,ite_mul]

theorem distribution : Distribution (A.column j) := by
  constructor
  · intro x
    refine Finset.sum_nonneg fun h _ => mul_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg
        (spin_nonneg le_rfl zero_lt_one _) (arm_nonneg A.innerOpen _))
        (arm_nonneg A.outerOpen _))
        (spin_nonneg (A.tipOpen j).1.le (A.tipOpen j).2 _)
    · unfold atom
      split <;> simp
  · have eq := A.expectation j (fun _ => 1)
    simp only [mul_one,weight] at eq
    rw [eq,noise_split,spin_total,spin_total,arm_total,arm_total]
    simp

def bMoment (i : Arm) (v : Pattern → ℝ) := ∑ x, v x * (sign x.1 * sign (x.2 i))

def aMoment (i k : Arm) (v : Pattern → ℝ) := ∑ x, v x * (sign (x.2 i) * sign (x.2 k))

theorem b_moment (i : Arm) : bMoment i (A.column j) =
    A.outer i * A.tip j * (if i = j then 1 else A.inner i * A.inner j) := by
  unfold bMoment
  rw [A.expectation]
  have eq := noise_split (spinMass 0)
    (fun s => armMass A.inner s * (sign (s i) * sign (s j)))
    (fun s => armMass A.outer s * sign (s i)) (fun s => spinMass (A.tip j) s * sign s)
  rw [spin_total,arm_second,arm_first,spin_first] at eq
  rw [show A.outer i * A.tip j * (if i = j then 1 else A.inner i * A.inner j) =
    1 * (if i = j then 1 else A.inner i * A.inner j) * A.outer i * A.tip j by ring,← eq]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [weight,sample,sign_xor]
  linear_combination (spinMass 0 h.1 * armMass A.inner h.2.1 * armMass A.outer h.2.2.1 *
    spinMass (A.tip j) h.2.2.2 * sign (h.2.1 i) * sign (h.2.1 j) * sign (h.2.2.1 i) *
    sign h.2.2.2) * sign_mul_self h.1

theorem a_moment (i k : Arm) (hne : i ≠ k) :
    aMoment i k (A.column j) = A.outer i * A.outer k * (A.inner i * A.inner k) := by
  unfold aMoment
  rw [A.expectation]
  have eq := noise_split (spinMass 0)
    (fun s => armMass A.inner s * (sign (s i) * sign (s k)))
    (fun s => armMass A.outer s * (sign (s i) * sign (s k))) (spinMass (A.tip j))
  rw [spin_total,arm_second,arm_second,spin_total] at eq
  simp only [hne,ite_false] at eq
  rw [show A.outer i * A.outer k * (A.inner i * A.inner k) =
    1 * (A.inner i * A.inner k) * (A.outer i * A.outer k) * 1 by ring,← eq]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [weight,sample,sign_xor]
  linear_combination (spinMass 0 h.1 * armMass A.inner h.2.1 * armMass A.outer h.2.2.1 *
    spinMass (A.tip j) h.2.2.2 * sign (h.2.1 i) * sign (h.2.1 k) * sign (h.2.2.1 i) *
    sign (h.2.2.1 k)) * sign_mul_self h.1

end Tripod

end Quartet

end OrderedDisplays
