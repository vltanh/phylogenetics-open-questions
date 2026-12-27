module

public import DisplayedAssignment.GlobalDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

theorem positive_grid {A : Type} [Fintype A] [Nonempty A] (m : ℕ)
    (hm : Fintype.card A < m) (p : A → ℝ) (hn : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    ∃ q, gridRow m q ∧ ∀ a, ((m - Fintype.card A : ℝ) / m) * p a ≤ q a := by
  let r := (m - Fintype.card A : ℝ)
  have hr : 0 < r := sub_pos.mpr (by exact_mod_cast hm)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm
  let n := fun a => ⌊r * p a⌋₊ + 1
  have hsum : ∑ a, n a ≤ m := by
    have h : (∑ a, (n a : ℝ)) ≤ m := by
      calc
        _ ≤ ∑ a, (r * p a + 1) := by
          refine sum_le_sum fun a _ => ?_
          simp only [n, Nat.cast_add, Nat.cast_one]
          exact add_le_add_left (Nat.floor_le (mul_nonneg hr.le (hn a))) _
        _ = m := by
          rw [sum_add_distrib, ← mul_sum, ht]
          simp [r]
    exact_mod_cast h
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  let c := fun a => n a + if a = a₀ then m - ∑ x, n x else 0
  have hc : ∑ a, c a = m := by
    unfold c
    rw [sum_add_distrib, Fintype.sum_ite_eq']
    omega
  have hl (a : A) : n a ≤ c a := Nat.le_add_right _ _
  refine ⟨fun a => c a / (m : ℝ), ⟨c, hc, fun a => lt_of_lt_of_le (Nat.succ_pos _) (hl a),
    fun _ => rfl⟩, fun a => ?_⟩
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm'.le
  change r * p a ≤ ↑(c a)
  have hlt : r * p a < ↑(n a) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (r * p a)
  exact hlt.le.trans (by exact_mod_cast hl a)

theorem alignment_bound {I F U : Type} [Fintype I] [Fintype F] [Fintype U]
    (allowed : I → U → Prop) (p q : U → F → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hp : ∀ u f, 0 ≤ p u f) (hq : ∀ u f, r * p u f ≤ q u f) :
    r ^ (Fintype.card F * Fintype.card I) * alignment allowed p ≤ alignment allowed q := by
  let site := fun (w : U → F → ℝ) i u => if allowed i u then ∏ f, w u f else 0
  have hn (i : I) (u : U) : 0 ≤ site p i u := by
    unfold site
    split
    · exact prod_nonneg (fun f _ => hp u f)
    · exact le_rfl
  unfold alignment
  rw [pow_mul, ← card_univ (α := I), ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg hr _) (sum_nonneg fun u _ => hn i u))
    (fun i _ => ?_)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  split
  · rw [← card_univ (α := F), ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun f _ => mul_nonneg hr (hp u f)) (fun f _ => hq u f)
  · simp

theorem alignment_grid {I F U R A : Type} [Fintype I] [Fintype F] [Fintype U]
    [Fintype A] [Nonempty A] (m : ℕ) (hm : Fintype.card A < m)
    (allowed : I → U → Prop) (row : U → F → R) (state : U → F → A)
    (p : R → A → ℝ) (hn : ∀ j a, 0 ≤ p j a) (ht : ∀ j, ∑ a, p j a = 1) :
    ∃ q : R → A → ℝ, (∀ j, gridRow m (q j)) ∧
      ((m - Fintype.card A : ℝ) / m) ^ (Fintype.card F * Fintype.card I) *
        alignment allowed (fun u f => p (row u f) (state u f)) ≤
          alignment allowed (fun u f => q (row u f) (state u f)) := by
  choose q hq hg using fun j => positive_grid m hm (p j) (hn j) (ht j)
  exact ⟨q, hq, alignment_bound allowed _ _ _
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm.le)) (Nat.cast_nonneg _))
    (fun _ _ => hn _ _) (fun _ _ => hg _ _)⟩

theorem profile_gap (r best target : ℝ) (n : ℕ) (hr : 0 < r) (ht : 0 < target)
    (h : r ^ n * target ≤ best) :
    Real.log target - Real.log best ≤ -(n : ℝ) * Real.log r := by
  have hle := Real.log_le_log (mul_pos (pow_pos hr n) ht) h
  rw [Real.log_mul (pow_pos hr n).ne' ht.ne', Real.log_pow] at hle
  linarith

end DisplayedAssignment
