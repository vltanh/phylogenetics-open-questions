module

public import SampledNetwork.Damage

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

namespace Damage

open Bayes

variable {m b g : ℕ}

lemma all_rich (m g b : ℕ) (η : ℝ) :
    (∑ a : Flags m g, if scarce b a then 0 else flagMass η a) =
    (1-sparseTail m η b)^g := by
  let rich := fun x : Column m => ¬(univ.filter fun i => x i = true).card ≤ 2*b
  let f := fun (_ : Fin g) (x : Column m) => if rich x then wt η x else 0
  have one (j : Fin g) : ∑ x, f j x = 1 - sparseTail m η b := by
    rw [← norm m η,sparseTail,eventMass,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : (univ.filter fun i => x i = true).card ≤ 2*b <;> simp [f,rich,h,wt]
  calc
    _ = ∑ y : Fin g → Column m, ∏ j, f j (y j) := by
      refine Fintype.sum_equiv (Bayes.trans m g) _ _ ?_
      intro a
      unfold f
      rw [Fintype.prod_ite_zero]
      have eq : (∀ j, rich (Bayes.trans m g a j)) ↔ ¬scarce b a := by
        simp [rich,scarce,Bayes.trans]
      simp only [eq,ite_not]
      have fact : flagMass η a = ∏ j, wt η (Bayes.trans m g a j) := prod_comm
      rw [fact]
    _ = ∏ j, ∑ x, f j x := (Fintype.prod_sum f).symm
    _ = _ := by simp [one]

lemma scarce_mass (m g b : ℕ) (η : ℝ) :
    (∑ a : Flags m g, if scarce b a then flagMass η a else 0) =
    1 - (1-sparseTail m η b)^g := by
  rw [← all_rich m g b η,← flags_total m g η,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  split <;> simp

lemma paired_loss {l : Word g → ℝ} (j : Fin g)
    (pair : ∀ r, 1 ≤ l r + l (flip j r)) :
    (∑ _ : Word g, (1:ℝ)) ≤ 2 * ∑ r, l r := by
  have eq : ∑ r, l (flip j r) = ∑ r, l r := Equiv.sum_comp ((swap_twice j).toPerm _) l
  simpa only [sum_add_distrib,eq,two_mul] using sum_le_sum (s := univ) (fun r _ => pair r)

lemma average (η : ℝ) (hη : 0 < η ∧ η ≤ 1/2)
    (l : Word g → Flags m g → ℝ) (nn : ∀ r a, 0 ≤ l r a)
    (pairs : ∀ a, scarce b a → ∃ j, ∀ r, 1 ≤ l r a + l (flip j r) a) :
    ∃ r, (1 - (1-sparseTail m η b)^g)/2 ≤ ∑ a, flagMass η a * l r a := by
  have nonneg (a : Flags m g) : 0 ≤ flagMass η a := by
    apply prod_nonneg
    intro i _
    apply prod_nonneg
    intro j _
    split <;> linarith [hη.1,hη.2]
  have aux (a : Flags m g) :
      (∑ _ : Word g, if scarce b a then flagMass η a else 0) ≤
        2 * ∑ r, flagMass η a * l r a := by
    by_cases h : scarce b a
    · obtain ⟨j,hj⟩ := pairs a h
      have e := mul_le_mul_of_nonneg_left
        (paired_loss (l := fun r => l r a) j hj) (nonneg a)
      simpa only [mul_sum, mul_one, ite_eq_left h, mul_left_comm (flagMass η a) 2] using e
    simp only [ite_eq_right h,sum_const_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun r _ => mul_nonneg (nonneg a) (nn r a))
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty univ_nonempty
    (fun r _ => (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (bad r))
  have le := sum_le_sum (s := univ) (fun a _ => aux a)
  rw [sum_comm,← mul_sum,sum_comm (s := (univ : Finset (Flags m g)))] at le
  simp only [scarce_mass] at le
  rw [← sum_mul,mul_comm] at strict
  exact (not_lt_of_ge le) strict

end Damage

end

end SampledNetwork
