module
public import SkeletonLaw.Weights
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem margin (s : Finset ℕ) (p : ℕ → ℝ) (a b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (ha : 0 ≤ a) (hb : a ≤ b)
    (small : ∀ i ∈ s, p i ≤ b) :
    |a * (∏ i ∈ s, (1-p i)) - a| ≤ s.card * b^2 := by
  have pb := ha.trans hb
  have h : (∏ i ∈ s, (1-p i)) ≤ 1 :=
    prod_le_one₀ (fun i hi => sub_nonneg.mpr (hp i hi).2) (fun i hi => sub_le_self _ (hp i hi).1)
  have l : 1-(s.card:ℝ)*b ≤ ∏ i ∈ s, (1-p i) := by
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have g := ih (fun j hj => hp j (mem_insert_of_mem hj)) (fun j hj => small j (mem_insert_of_mem hj))
      have u := hp i (mem_insert_self _ _)
      apply le_trans _ (mul_le_mul_of_nonneg_left g (sub_nonneg.mpr u.2))
      have v := mul_nonneg u.1 (show 0 ≤ (s.card:ℝ)*b by positivity)
      nlinarith [small i (mem_insert_self _ _)]
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right ha h))]
  nlinarith only [mul_le_mul_of_nonneg_left l ha,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (s.card:ℝ)*b by positivity)]

theorem counts {I : Type*} [DecidableEq I] (s a : Finset I) (sub : a ⊆ s) (w : I → ℝ) :
    (∑ i ∈ s, w i * hit a i) = ∑ i ∈ a, w i := by
  have h : s.filter (fun i => i ∈ a) = a := by ext; simp; exact fun h => sub h
  simp only [hit,mul_ite,mul_one,mul_zero,← sum_filter,h]

theorem repeats {I : Type*} [DecidableEq I] (s a : Finset I) (sub : a ⊆ s) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, hit a i * hit a j) = (a.card:ℝ)*(a.card-1:ℝ) := by
  have h (i : I) (hi : i ∈ s) :
      (∑ j ∈ s.erase i, hit a i * hit a j) = ((a.card:ℝ)-1)*hit a i := by
    rw [← mul_sum,sum_erase_eq_sub (f:=hit a) hi]
    have g := counts s a sub (fun _ => 1)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at g
    rw [g]
    by_cases t : i ∈ a <;> simp [hit,t]
  rw [sum_congr rfl h, counts s a sub (fun _ => (a.card:ℝ)-1)]
  simp only [sum_const,nsmul_eq_mul]

theorem point {I : Type*} [DecidableEq I] (s a : Finset I) (sub : a ⊆ s)
    (w : I → ℝ) (u : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (empty : a = ∅ → u = 1) (one : ∀ i, a = {i} → u = 1 - w i) :
    |u - (1 - ∑ i ∈ s, w i * hit a i)| ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, hit a i * hit a j := by
  rw [counts s a sub,repeats s a sub]
  by_cases z : a.card = 0
  · have t := card_eq_zero.mp z
    simp [empty t,t]
  by_cases c : a.card = 1
  · obtain ⟨i,e⟩ := card_eq_one.mp c
    simp [one i e,e]
  have t : (2:ℝ) ≤ a.card := by exact_mod_cast (show 2 ≤ a.card by omega)
  have l := sum_nonneg (s:=a) fun i hi => (hw i (sub hi)).1
  have r := sum_le_sum (s:=a) fun i hi => (hw i (sub hi)).2
  simp only [sum_const,nsmul_eq_mul,mul_one] at r
  rw [abs_le]
  constructor <;> nlinarith [hu.1,hu.2]

end SkeletonLaw
