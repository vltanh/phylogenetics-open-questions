import FastTree.Run

namespace FastTree

open Finset
open scoped BigOperators

theorem sum_range_cut {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (m r : ℕ) (hr : r ≤ m) :
    (∑ i ∈ range m, if i < r then f i else 0) = ∑ i ∈ range r, f i := by
  induction m generalizing r with
  | zero =>
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst r
      simp
  | succ m ih =>
      by_cases h : r ≤ m
      · rw [sum_range_succ, if_neg (by omega), ih r h, add_zero]
      · have he : r = m+1 := by omega
        subst r
        apply sum_congr rfl
        intro i hi
        simp [mem_range.mp hi]

theorem sum_initial_nat (m r : ℕ) (hr : r ≤ m) :
    (∑ i : Fin m, if i.val < r then 1 else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (1 : ℕ) else 0),
    sum_range_cut (fun _ => (1 : ℕ)) m r hr]
  simp

theorem sum_initial_int (m r : ℕ) (hr : r ≤ m) :
    (∑ i : Fin m, if i.val < r then (1 : ℤ) else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (1 : ℤ) else 0),
    sum_range_cut (fun _ => (1 : ℤ)) m r hr]
  simp

theorem sum_gt_except {n : ℕ} (i j : Fin n) (hij : i < j) :
    (∑ k : Fin n, if i < k ∧ j ≠ k then (1 : ℤ) else 0) = (n : ℤ)-i.val-2 := by
  classical
  have point (k : Fin n) :
      (if i < k ∧ j ≠ k then (1 : ℤ) else 0) =
        1 - (if k.val < i.val+1 then 1 else 0) - (if k = j then 1 else 0) := by
    by_cases hik : i < k <;> by_cases hkj : k = j <;> simp_all <;> omega
  simp_rw [point]
  rw [sum_sub_distrib, sum_sub_distrib,
    sum_initial_int n (i.val+1) (by omega)]
  simp <;> ring

theorem input_symm (n : ℕ) (x y z : Taxon n) : input n x y z ↔ input n y x z := by
  rcases x with _ | (i | d) <;> rcases y with _ | (j | e) <;>
    rcases z with _ | (k | f) <;> simp [input, and_comm, and_left_comm, and_assoc, ne_comm]

theorem weight_symm (n : ℕ) (x y : Taxon n) :
    closeness (input n) x y = closeness (input n) y x :=
  closeness_symm (input n) (input_symm n) x y

theorem positive_nonneg {V : Type*} [Fintype V] [LinearOrder V]
    (R : V → V → V → Prop) (x y : V) : 0 ≤ positive R x y := by
  classical
  unfold positive
  exact sum_nonneg (fun z _ => by split_ifs <;> omega)

theorem anchor_weight {n : ℕ} (i : Fin n) :
    closeness (input n) (anchor n) (main i) = 2*(n : ℤ)-i.val := by
  classical
  have hi : i.val ≤ 2*n := by omega
  have h := sum_initial_int (2*n) (2*n-i.val) (Nat.sub_le _ _)
  calc
    closeness (input n) (anchor n) (main i) =
        ∑ d : Fin (2 * n), if d.val < 2 * n - i.val then (1 : ℤ) else 0 := by
      simp [closeness, positive, anchor, main, input, Fintype.sum_option,
        Fintype.sum_sum_type, -Finset.sum_boole]
      apply sum_congr rfl
      intro d _
      by_cases hd : d.val < 2 * n - i.val <;> simp [hd]
    _ = _ := by
      simpa only [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_ofNat] using h

theorem main_weight {n : ℕ} (i j : Fin n) (hij : i < j) :
    closeness (input n) (main i) (main j) = 2*(i.val : ℤ)-(n : ℤ)+2 := by
  classical
  have hp (k : Fin n) : (k < i ∧ k < j ∧ i ≠ j) ↔ k.val < i.val := by
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, lt_trans h hij, ne_of_lt hij⟩
  have pos : positive (input n) (main i) (main j) = i.val := by
    simpa [positive, main, input, Fintype.sum_option, Fintype.sum_sum_type, hp] using
      sum_initial_int n i.val (Nat.le_of_lt i.isLt)
  have neg₁ : positive (fun a b c => input n a c b) (main i) (main j) = 0 := by
    simp [positive, main, input, Fintype.sum_option, Fintype.sum_sum_type,
      not_lt.mpr hij.le]
  have neg₂ : positive (fun a b c => input n b c a) (main i) (main j) =
      (n : ℤ)-i.val-2 := by
    simpa [positive, main, input, Fintype.sum_option, Fintype.sum_sum_type, hij] using
      sum_gt_except i j hij
  rw [closeness, pos, neg₁, neg₂]
  ring

theorem witness_weight_nonpos {n : ℕ} (d : Fin (2*n)) (y : Taxon n) :
    closeness (input n) (witness d) y ≤ 0 := by
  have h : positive (input n) (witness d) y = 0 := by
    classical
    rcases y with _ | (i | e) <;> simp [positive, input, witness]
  unfold closeness
  rw [h]
  have h₁ := positive_nonneg (fun a b c => input n a c b) (witness d) y
  have h₂ := positive_nonneg (fun a b c => input n b c a) (witness d) y
  linarith

theorem main_witness_weight {n : ℕ} (i : Fin n) (d : Fin (2*n)) :
    closeness (input n) (main i) (witness d) =
      -(if d.val < 2*n-i.val then (1 : ℤ) else 0) := by
  classical
  simp [closeness, positive, main, witness, input, Fintype.sum_option, Fintype.sum_sum_type]
  by_cases hd : d.val < 2 * n - i.val <;> simp [hd]

theorem anchor_witness_weight {n : ℕ} (d : Fin (2*n)) :
    closeness (input n) (anchor n) (witness d) =
      -(∑ i : Fin n, if d.val < 2*n-i.val then (1 : ℤ) else 0) := by
  classical
  simp [closeness, positive, anchor, witness, input, Fintype.sum_option,
    Fintype.sum_sum_type, -Finset.sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hd : d.val < 2 * n - i.val <;> simp [hd]

theorem witnesses_weight {n : ℕ} (d e : Fin (2*n)) :
    closeness (input n) (witness d) (witness e) = 0 := by
  classical
  simp [closeness, positive, witness, input, Fintype.sum_option,
    Fintype.sum_sum_type]

theorem anchor_weight_high {n : ℕ} (i : Fin n) :
    (n : ℤ) < closeness (input n) (anchor n) (main i) := by
  rw [anchor_weight]
  have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  linarith

theorem main_weight_bound {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    closeness (input n) (main i) (main j) ≤ n := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [main_weight i j h]
    have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
    omega
  · rw [weight_symm n (main i) (main j), main_weight j i h]
    have hj : (j.val : ℤ) < n := by exact_mod_cast j.isLt
    omega

/-- Each main leaf's anchor edge strictly dominates every other incident edge. -/
theorem incident_anchor_dominates {n : ℕ} (i : Fin n) (y : Taxon n)
    (hy : y ≠ main i) (ha : y ≠ anchor n) :
    closeness (input n) (main i) y < closeness (input n) (anchor n) (main i) := by
  rcases y with _ | (j | d)
  · exact False.elim (ha rfl)
  · have hij : i ≠ j := by intro h; subst j; exact hy rfl
    exact lt_of_le_of_lt (main_weight_bound i j hij) (anchor_weight_high i)
  · change closeness (input n) (main i) (witness d) < _
    rw [weight_symm n (main i) (witness d)]
    have hn : (0 : ℤ) ≤ n := by positivity
    exact lt_of_le_of_lt (le_trans (witness_weight_nonpos d (main i)) hn)
      (anchor_weight_high i)

theorem earlier_anchor {n : ℕ} (k i : Fin n) (hki : k < i) :
    closeness (input n) (anchor n) (main i) <
      closeness (input n) (anchor n) (main k) := by
  rw [anchor_weight, anchor_weight]
  have h : (k.val : ℤ) < i.val := by exact_mod_cast hki
  linarith

theorem family_rankings_exist (n : ℕ) :
    ∃ r : Ranking (Taxon n), Sorted (closeness (input n)) r :=
  sorted_exists (closeness (input n)) (weight_symm n)

end FastTree
