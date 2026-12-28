module

public import TripartitionFibres.LayerIso
public import Mathlib.Data.Nat.Sqrt

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers

theorem any_family (b : List ℕ) : Family (width b) (volume b) (fun _ => True) := by
  induction b with
  | nil => exact seed
  | cons m b ih =>
    obtain ⟨w,_,ha,hb⟩ := expand_hidden ih m
    exact ⟨w,fun _ => trivial,ha,hb⟩

theorem comparison (u m : ℕ) :
    (∏ i ∈ range m, (2*(u+i)+1)) * (u+1)^m ≤
      choices u m * (u+1+m)^m := by
  have aux (v : ℕ) : ∏ _i ∈ range m, v = v^m := by simp
  rw [← aux,← aux,← prod_mul_distrib,choices,← prod_mul_distrib]
  apply prod_le_prod
  intro i hi
  have hn := mem_range.mp hi
  rw [show 2*(u+i)+1 = (2*u+1+i)+i by omega,add_mul,mul_add (2*u+1+i) (u+1) m]
  apply Nat.add_le_add_left
  rw [mul_comm i]
  exact Nat.mul_le_mul (by omega) hn.le

theorem comparison_large (u m b : ℕ) (hm : m ≤ b) :
    (∏ i ∈ range m, (2*(u+i)+1)) * (u+1)^b ≤
      choices u m * (u+1+m)^b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (comparison u m) (Nat.pow_le_pow_left (by omega) _)

theorem ratio (b : ℕ) (W : List ℕ) (hw : ∀ m ∈ W, m ≤ b) :
    oddProduct (width W) ≤ volume W * (2*width W+1)^W.length * (width W+1)^b := by
  induction W with
  | nil => simp [width,volume,oddProduct]
  | cons m rest ih =>
    let u := width rest
    let T := u+1+m
    let A := (2*T+1)^rest.length
    have hm := hw m (by simp)
    have h₁ : oddProduct u ≤ volume rest * A * (u+1)^b := by
      apply (ih (fun a ha => hw a (by simp [ha]))).trans
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by unfold T u;omega) _))
    have h₂ := comparison_large u m b hm
    have h₃ : 2*(u+m)+1 ≤ 2*T+1 := by unfold T;omega
    have h₄ : oddProduct T = oddProduct u * (∏ i ∈ range m, (2*(u+i)+1)) *
        (2*(u+m)+1) := by
      unfold oddProduct
      rw [show T = u+m+1 by unfold T;omega,prod_range_succ,prod_range_add]
    change oddProduct T ≤ volume rest * choices u m * (2*T+1)^(rest.length+1) * (T+1)^b
    rw [h₄,pow_succ]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (u+1)^b from Nat.pow_pos (by omega))
    calc
      _ = oddProduct u * ((∏ i ∈ range m, (2*(u+i)+1)) * (u+1)^b) * (2*(u+m)+1) := by ac_rfl
      _ ≤ (volume rest * A * (u+1)^b) * (choices u m * T^b) * (2*T+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
      _ ≤ (volume rest * A * (u+1)^b) * (choices u m * (T+1)^b) * (2*T+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by unfold A;ac_rfl

theorem partition (n b c : ℕ) (h : n ≤ (b+1)*c) :
    ∃ W, width W = n ∧ W.length ≤ c ∧ ∀ m ∈ W, m ≤ b := by
  induction c generalizing n with
  | zero =>
    rw [mul_zero] at h
    exact ⟨[],by simp [width,Nat.eq_zero_of_le_zero h]⟩
  | succ c ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨[],by simp [width]⟩
    by_cases he : n ≤ b+1
    · exact ⟨[n-1],by simp [width];omega,by simp,by simp;omega⟩
    rw [mul_add,mul_one] at h
    obtain ⟨W,hW,hl,hm⟩ := ih (n-(b+1)) (by omega)
    exact ⟨b::W,by simp [width,hW];omega,by simpa using hl,by simp;exact hm⟩

end Layers

open Layers

theorem layer_product (b : List ℕ) (hn : 0 < width b) :
    ∃ G : Fin (volume b) → Network (width b+1),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact layer_bound hn (any_family b)

theorem common_support_lower {n : ℕ} (hn : 0 < n) :
    ∃ r, oddProduct n ≤ r * (2*n+1)^(2*Nat.sqrt n+1) ∧
      ∃ G : Fin r → Network (n+1),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  obtain ⟨b,hw,hl,hm⟩ := partition n (Nat.sqrt n) (Nat.sqrt n+1) (Nat.lt_succ_sqrt n).le
  have he : 0 < width b := hw.symm ▸ hn
  have hf := layer_product b he
  rw [hw] at hf
  refine ⟨volume b,?_,hf⟩
  have hr := ratio _ _ hm
  rw [hw] at hr
  apply hr.trans
  rw [show 2*Nat.sqrt n+1 = Nat.sqrt n+1+Nat.sqrt n by omega,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hl))
    (Nat.pow_le_pow_left (by omega) _)

end TripartitionFibresChallenge
