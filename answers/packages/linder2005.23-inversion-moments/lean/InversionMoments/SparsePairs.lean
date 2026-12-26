module

public import InversionMoments.SparseDefs

open scoped Classical

public section

namespace InversionMoments

open Finset

variable {n m : ℕ}

private theorem near_count (L : ℕ) (a : Fin n) :
    ∑ i : Fin n, (if near L a i then (1 : ℝ) else 0) ≤ 2 * L := by
  let : NeZero n := ⟨a.pos.ne'⟩
  let S := univ.filter fun i : Fin n => i.val < L
  have h : (S.card : ℝ) ≤ L := by
    have q : S.card ≤ (range L).card :=
      card_le_card_of_injOn Fin.val (fun i p => mem_range.mpr (mem_filter.mp p).2)
        Fin.val_injective.injOn
    exact_mod_cast (by simpa using q : S.card ≤ L)
  let f (i : Fin n) := if i.val < L then (1 : ℝ) else 0
  have le : ∑ i, f i ≤ L := by simpa [f,S,sum_boole] using h
  have le' (e : Fin n ≃ Fin n) : ∑ i, f (e i) ≤ L := (Equiv.sum_comp e f).trans_le le
  rw [two_mul]
  refine le_trans ?_ (add_le_add (le' (Equiv.subLeft a)) (le' (Equiv.subRight a)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change (if near L a i then (1 : ℝ) else 0) ≤ f (a-i) + f (i-a)
  unfold near f
  split_ifs <;> norm_num
  tauto

private theorem pair_count (n L : ℕ) (hn : 0 < n) (i j : Fin m) (h : i ≠ j) :
    (∑ x : Fin m → Fin n, if near L (x i) (x j) then (1 : ℝ) else 0) ≤
      (n : ℝ)^m * (2 * L / n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let f (x : Fin m → Fin n) := if near L (x i) (x j) then (1 : ℝ) else 0
  let e (u : Fin n) := Equiv.addRight (fun k : Fin m => if k = j then u else 0)
  have eq : (n : ℝ) * (∑ x, f x) = ∑ x, ∑ u : Fin n, f (e u x) := by
    rw [sum_comm]
    simp [Equiv.sum_comp]
  have p (x : Fin m → Fin n) : ∑ u : Fin n, f (e u x) ≤ 2*L := by
    have u := (Equiv.sum_comp (Equiv.addLeft (x j))
      (fun a => if near L (x i) a then (1 : ℝ) else 0)).trans_le (near_count L (x i))
    refine le_trans (le_of_eq (sum_congr rfl ?_)) u
    intro v _
    simp [f,e,h]
    congr 1
  have r := (eq.trans_le (sum_le_sum fun x _ => p x))
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at r
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n : ℝ)),mul_comm]
  exact r

theorem conditional_crowds (n L m : ℕ) (hn : 0 < n) :
    crowdMean n L m ≤ (m : ℝ) * ((m:ℝ)-1) * (2 * L / n) := by
  let f (x : Fin m → Fin n) (i j : Fin m) := if near L (x i) (x j) then (1 : ℝ) else 0
  have rows (i : Fin m) :
      ∑ x : Fin m → Fin n, ∑ j ∈ univ.erase i, f x i j ≤
        ((m:ℝ)-1) * ((n:ℝ)^m * (2 * L / n)) := by
    rw [sum_comm]
    have q := sum_le_sum (s := univ.erase i) fun j p =>
      pair_count n L hn i j (Ne.symm (mem_erase.mp p).1)
    simpa [f,card_erase_of_mem,Nat.cast_sub (show 1 ≤ m from i.pos)] using q
  have col (x : Fin m → Fin n) :
      ((crowded L x).card : ℝ) ≤ ∑ i, ∑ j ∈ univ.erase i, f x i j := by
    unfold crowded
    rw [← sum_boole]
    refine sum_le_sum fun i _ => ?_
    have pos (j : Fin m) (_ : j ∈ univ.erase i) : 0 ≤ f x i j := by
      unfold f
      split <;> norm_num
    split
    next h =>
      obtain ⟨j,p,q⟩ := h
      refine le_trans ?_ (single_le_sum pos (mem_erase.mpr ⟨Ne.symm p,mem_univ _⟩))
      simp [f,q]
    exact sum_nonneg pos
  rw [crowdMean,div_le_iff₀ (by positivity : (0:ℝ)<n^m)]
  refine (sum_le_sum fun x _ => col x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun i _ => rows i).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end InversionMoments
