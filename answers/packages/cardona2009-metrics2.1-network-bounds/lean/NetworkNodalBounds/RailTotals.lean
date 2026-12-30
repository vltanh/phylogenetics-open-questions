module

public import NetworkNodalBounds.RailPairs

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} {p q : Fin n ≃ Fin n} {i j : Fin n}


theorem down_sum (a b : ℕ) (h : a ≤ b) :
    2 * ∑ i ∈ range b, (a-i) = a*(a+1) := by
  induction b generalizing a with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    cases a with
    | zero => simp
    | succ a =>
      rw [sum_range_succ',Nat.mul_add]
      simp only [Nat.add_sub_add_right,Nat.sub_zero]
      rw [ih a (by omega)]
      ring

theorem count_lt (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ range b, if i < a then 1 else 0) = a := by
  have h' : (range b).filter (· < a) = range a := by
    ext i
    simp;omega
  rw [← sum_filter,h']
  simp

theorem weight_sum (m a : ℕ) (ha : a ≤ m) :
    (∑ b ∈ range (m+1), core (m+1) a b) + (if a = m then m-1 else 0) = (a-1)*a := by
  rw [sum_range_succ']
  have h (b : ℕ) : core (m+1) a (b+1) +
      (if a = m then (if b < a-1 then 1 else 0) else 0) = 2*(a-1-b) := by
    simp [core]
    split_ifs <;> omega
  have he := sum_congr (s₁:=range m) rfl (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,down_sum _ _ (by omega)] at he
  have ho : (a-1)*(a-1+1) = (a-1)*a := by
    cases a <;> simp
  have hs : (∑ b ∈ range m, if a = m then (if b < a-1 then 1 else 0) else 0) =
      (if a = m then m-1 else 0) := by
    by_cases e : a = m
    · subst a
      simp only [ite_true]
      exact count_lt _ _ (by omega)
    simp [e]
  rw [hs,ho] at he
  rw [show core (m+1) a 0 = 0 by simp [core],Nat.add_zero]
  exact he

theorem square_sum (m : ℕ) :
    3 * (∑ a ∈ range (m+1), (a-1)*a) + m = m^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.mul_add,Nat.add_sub_cancel]
    rw [show (m+1)^3 = m^3 + 3*(m*(m+1)) + 1 by ring,← ih]
    omega

def mass (n : ℕ) := ((n-1)^3 - (n-1))/3 - (n-2)

theorem mass_eq (n : ℕ) (hn : 3 ≤ n) (p : Fin n ≃ Fin n) :
    ∑ i, ∑ j, weights p i j = mass n := by
  unfold weights
  have eq (i : Fin n) := total_rows (core n (p i).val) p
  simp only [eq]
  rw [total_rows (fun a => ∑ b ∈ range n, core n a b) p]
  let m := n-1
  have e : n = m+1 := by unfold m; omega
  rw [e]
  have he := sum_congr (s₁:=range (m+1)) rfl
    (fun a ha => weight_sum m a (by have := mem_range.mp ha;omega))
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_self _))] at he
  have := square_sum m
  simp only [mass,Nat.add_sub_cancel]
  rw [← he] at this
  omega


end Family

end NetworkNodalBoundsChallenge
