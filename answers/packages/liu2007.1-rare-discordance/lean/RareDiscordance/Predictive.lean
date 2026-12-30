module

public import RareDiscordance.Counting

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {m n : ℕ}

lemma rising_nonneg (a j : ℕ) : 0 ≤ rising a j := by
  unfold rising
  exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma rising_pos {a : ℕ} (ha : 0 < a) (j : ℕ) : 0 < rising a j := by
  unfold rising
  exact Finset.prod_pos fun _ _ => by positivity

lemma total_pos [Nonempty (Fin m)] (a : Counts m) (ha : ∀ g, 0 < a g) :
    0 < total a := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty

lemma dirichlet_nonneg (a d : Counts m) : 0 ≤ dirichletMoment a d := by
  exact div_nonneg (Finset.prod_nonneg fun _ _ => rising_nonneg _ _) (rising_nonneg _ _)

/-- `lem:moments` A count increment multiplies the moment by a predictive fraction. -/
theorem predictive_update (a d : Counts m) (g : Fin m) :
    dirichletMoment a (bump d g) =
      ((a g : ℚ) + d g) / ((total a : ℚ) + total d) * dirichletMoment a d := by
  have up (u v : ℕ) : rising u (1 + v) = ((u : ℚ) + v) * rising u v := by
    rw [Nat.add_comm, rising, Finset.prod_range_succ, rising, Nat.cast_add, mul_comm]
  have h (i : Fin m) : rising (a i) (bump d g i) =
      (if g = i then (a g : ℚ) + d g else 1) * rising (a i) (d i) := by
    by_cases h : g = i
    · subst i
      simp [bump, up]
    · simp [bump, h]
  unfold dirichletMoment
  rw [total_bump, up]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  rw [div_mul_div_comm]

/-- `lem:moments` The next predictive alternatives sum to the current weight. -/
theorem predictive_mass [Nonempty (Fin m)] (a d : Counts m) (ha : ∀ g, 0 < a g) :
    ∑ g, dirichletMoment a (bump d g) = dirichletMoment a d := by
  have hp : (0 : ℚ) < total a := by exact_mod_cast total_pos a ha
  simp only [predictive_update, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  change (((total a : ℚ) + total d) / ((total a : ℚ) + total d)) * _ = _
  rw [div_self (by positivity), one_mul]

lemma flag_prior_nonneg (eps : ℚ) (he : 0 ≤ eps ∧ eps ≤ 1) (f : Option (Fin m)) :
    0 ≤ unitFlags eps f := by
  cases f
  · exact sub_nonneg.mpr he.2
  · exact he.1

lemma prior_nonneg (eps : ℚ) (a : Counts m) (he : 0 ≤ eps ∧ eps ≤ 1)
    (z : Fin n → Option (Fin m)) : 0 ≤ assignmentPrior eps a z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => flag_prior_nonneg eps he _) (dirichlet_nonneg _ _)

lemma some_sum [Nonempty (Fin m)] (a : Counts m) (ha : ∀ g, 0 < a g) (eps : ℚ)
    (z : Fin n → Option (Fin m)) (d : ℕ) :
    (∑ g, if total (countFlags (prepend (some g) z)) = d then
      assignmentPrior eps a (prepend (some g) z) else 0) =
       eps * (if 1 + total (countFlags z) = d then assignmentPrior eps a z else 0) := by
  have h (g : Fin m) : assignmentPrior eps a (prepend (some g) z) =
      (eps * ∏ i, unitFlags eps (z i)) * dirichletMoment a (bump (countFlags z) g) := by
    rw [assignmentPrior, count_some, Fin.prod_univ_succ]
    rfl
  simp only [h, count_some, total_bump, Finset.sum_ite_irrel, ← Finset.mul_sum,
    predictive_mass _ _ ha, Finset.sum_const_zero]
  simp only [assignmentPrior, mul_ite, mul_zero, mul_assoc]

lemma count_step [Nonempty (Fin m)] (a : Counts m) (ha : ∀ g, 0 < a g) (eps : ℚ)
    (n d : ℕ) :
    countWeight a eps (n + 1) d = (1 - eps) * countWeight a eps n d +
      eps * ∑ z : Fin n → Option (Fin m),
        if 1 + total (countFlags z) = d then assignmentPrior eps a z else 0 := by
  rw [countWeight, sum_prepend, Fintype.sum_option]
  congr 1
  · rw [countWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [count_none, mul_ite, mul_zero]
    split
    · rw [assignmentPrior, assignmentPrior, count_none, Fin.prod_univ_succ, ← mul_assoc]
      rfl
    · rfl
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => some_sum a ha eps z d

lemma pascal (eps : ℚ) (n j : ℕ) :
    binomialWeight eps (n + 1) (j + 1) =
      (1 - eps) * binomialWeight eps n (j + 1) + eps * binomialWeight eps n j := by
  unfold binomialWeight
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
  rcases lt_or_ge j n with h | h
  · rw [show n - j = n - (j + 1) + 1 by omega, pow_succ (1 - eps), pow_succ eps]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega), pow_succ eps]
    push_cast
    ring

/-- `prop:tail` The integrated prior on flag totals is binomial. -/
theorem count_binomial [Nonempty (Fin m)] (a : Counts m) (ha : ∀ g, 0 < a g)
    (eps : ℚ) (n d : ℕ) :
    countWeight a eps n d = binomialWeight eps n d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [countWeight, total, countFlags, assignmentPrior, dirichletMoment,
        rising, binomialWeight]
    | succ d => simp [countWeight, total, countFlags, binomialWeight,
        Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    rw [count_step a ha eps]
    cases d with
    | zero =>
      simp [ih, binomialWeight, pow_succ, mul_comm]
    | succ d =>
      rw [ih, pascal, ← ih d]
      simp only [add_comm 1, Nat.add_right_cancel_iff, countWeight]

end RareDiscordance
