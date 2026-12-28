module

public import DSelection.Directional

@[expose] public section
namespace DSelection
open Finset

theorem antisymmetric_average {H : Type*} [Fintype H] (p w : H → ℝ) (g : H → H → ℝ)
    (anti : ∀ x y, g y x = -g x y) :
    paired p (reweight p w) g =
      paired p p (fun x y => (w y - w x) * g x y) / (2 * avg p w) := by
  have swap : paired p p (fun x y => w x * g x y) =
      -paired p p (fun x y => w y * g x y) := by
    simp only [paired,avg,mul_sum, ← sum_neg_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [anti x y]
    ring
  have h : paired p p (fun x y => (w y - w x) * g x y) =
      paired p p (fun x y => w y * g x y) - paired p p (fun x y => w x * g x y) := by
    simp only [paired,avg,sub_mul,mul_sub,sum_sub_distrib]
  rw [h,swap]
  have e : paired p (reweight p w) g =
      paired p p (fun x y => w y * g x y) / avg p w := by
    unfold paired
    simp only [avg_reweight]
    simp only [avg,div_eq_mul_inv, mul_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  rw [e,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem tally_bound {I : Type*} [Fintype I] (x y z : I → Bool) :
    tally x y z + tally y x z ≤ ∑ i, if z i then 1 else 0 := by
  rw [tally,tally,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases x i <;> cases y i <;> cases z i <;> simp

theorem tally_difference {I : Type*} [Fintype I] (x y z : I → Bool) :
    (tally x y z : ℝ) - tally y x z =
      ∑ i, if z i then (if y i then (1:ℝ) else 0) - (if x i then 1 else 0) else 0 := by
  simp only [tally,Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases a : x i <;> cases b : y i <;> cases c : z i <;> norm_num [a,b,c]

theorem zero_tally_order {I : Type*} [Fintype I] (x y z : I → Bool)
    (all : ∀ i, z i = true) (h : tally y x z = 0) : alleleOrder x y := by
  intro i xi
  cases yi : y i with
  | true => rfl
  | false =>
    have u := single_le_sum
      (f:=fun j => if y j = false ∧ x j = true ∧ z j = true then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [tally] at h
    rw [h] at u
    simp [yi,xi,all] at u

theorem score_antisymmetric {I : Type*} [Fintype I] (x y z : I → Bool) :
    ratioPayoff (patterns y x z) = -ratioPayoff (patterns x y z) := by
  simp only [patterns,ratioPayoff]
  rw [add_comm (tally y x z:ℝ), ← neg_div,neg_sub]

theorem full_mask_pair {I H : Type*} [Fintype I] (small : Fintype.card I ≤ 2)
    (Y : H → I → Bool) (z : I → Bool) (all : ∀ i, z i = true) (w : H → ℝ)
    (inc : ∀ x y, alleleOrder (Y x) (Y y) → w x ≤ w y) (x y : H) :
    0 ≤ (w y - w x) * ratioPayoff (patterns (Y x) (Y y) z) := by
  let a := tally (Y x) (Y y) z
  let b := tally (Y y) (Y x) z
  have size : a+b ≤ 2 := by
    have h := tally_bound (Y x) (Y y) z
    simp only [all, ↓reduceIte,sum_const,card_univ,smul_eq_mul,mul_one] at h
    exact h.trans small
  change 0 ≤ (w y - w x) * (((a:ℝ)-b)/(a+b:ℝ))
  by_cases eq : a = b
  · simp [eq]
  by_cases h : b = 0
  · have le := inc x y (zero_tally_order _ _ _ all h)
    rw [h]
    simp only [Nat.cast_zero,sub_zero,add_zero]
    exact mul_nonneg (sub_nonneg.mpr le) (by positivity)
  have az : a = 0 := by omega
  have le := inc y x (zero_tally_order _ _ _ all az)
  rw [az]
  simp only [Nat.cast_zero,zero_sub,zero_add,neg_div,mul_neg]
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (by positivity))


theorem paired_marginal {I H : Type*} [Fintype I] [Fintype H] (Y : H → I → Bool)
    (p q : H → ℝ) (hp : Law p) (hq : Law q) (z : I → Bool) :
    paired p q (fun x y => (tally (Y x) (Y y) z : ℝ) - tally (Y y) (Y x) z) =
      ∑ i, if z i then avg q (fun y => if Y y i then 1 else 0) -
        avg p (fun x => if Y x i then 1 else 0) else 0 := by
  simp only [paired,avg,tally_difference,mul_sum]
  simp_rw [show ∀ x, (∑ y, ∑ i, p x * (q y *
      (if z i then (if Y y i then (1:ℝ) else 0) - (if Y x i then 1 else 0) else 0))) =
    ∑ i, ∑ y, p x * (q y *
      (if z i then (if Y y i then (1:ℝ) else 0) - (if Y x i then 1 else 0) else 0))
    from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases h : z i with
  | false => simp
  | true =>
    simp only [↓reduceIte,mul_sub,sum_sub_distrib, ← mul_sum, ← sum_mul,hq.2,hp.2,one_mul]

theorem one_active {I : Type*} [Fintype I] (x y z : I → Bool)
    (few : (∑ i, if z i then (1:ℕ) else 0) ≤ 1) :
    ratioPayoff (patterns x y z) = (tally x y z : ℝ) - tally y x z := by
  have h := (tally_bound x y z).trans few
  have e : tally x y z + tally y x z = 0 ∨ tally x y z + tally y x z = 1 := by omega
  simp only [ratioPayoff,patterns, ← Nat.cast_add]
  rcases e with e|e
  · rw [show tally x y z = 0 by omega,show tally y x z = 0 by omega]
    simp
  · simp [e]

theorem short_panel {I H : Type*} [Fintype I] [Fintype H] (small : Fintype.card I ≤ 2)
    (Y : H → I → Bool) (p w : H → ℝ) (hp : Law p)
    (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w)
    (inc : ∀ x y, alleleOrder (Y x) (Y y) → w x ≤ w y)
    (marg : ∀ i, avg p (fun x => if Y x i then 1 else 0) ≤
      avg (reweight p w) (fun y => if Y y i then 1 else 0)) (z : I → Bool) :
    0 ≤ paired p (reweight p w) (fun x y => ratioPayoff (patterns (Y x) (Y y) z)) := by
  by_cases all : ∀ i, z i = true
  · rw [antisymmetric_average p w _ (fun x y => score_antisymmetric (Y x) (Y y) z)]
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro x _
    apply mul_nonneg (hp.1 x)
    apply sum_nonneg
    intro y _
    exact mul_nonneg (hp.1 y) (full_mask_pair small Y z all w inc x y)
  obtain ⟨j,hj⟩ := not_forall.mp all
  have strict : (∑ i, if z i then (1:ℕ) else 0) < ∑ _ : I, (1:ℕ) := by
    apply sum_lt_sum (fun i _ => by split <;> decide)
    exact ⟨j,mem_univ _,by simp [hj]⟩
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at strict
  have few : (∑ i, if z i then (1:ℕ) else 0) ≤ 1 := by omega
  simp_rw [fun x y => one_active (Y x) (Y y) z few]
  rw [paired_marginal Y p _ hp (reweight_law p w hp hw pos)]
  exact sum_nonneg fun i _ => by split; exact sub_nonneg.mpr (marg i); exact le_rfl

end DSelection
