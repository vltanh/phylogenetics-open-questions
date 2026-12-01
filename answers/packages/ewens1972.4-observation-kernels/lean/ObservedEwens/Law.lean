module
public import ObservedEwens.Defs
import Mathlib.Tactic

public noncomputable section
namespace ObservedEwens
open Polynomial
open scoped BigOperators

theorem weight_pos {n} (b : Latent n) : 0 < weight b :=
  Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _

theorem normalizer_pos (n) {t : ℝ} (ht : 0 < t) : 0 < normalizer n t :=
  Finset.prod_pos fun _ _ => by positivity

private theorem weight_left {n} (b : Latent n) : weight b.extendLeft = weight b := by
  change (∏ i : Fin (b.length + 1), (Nat.factorial (Fin.cons (α := fun _ => ℕ) 1 b.partSize i - 1) : ℝ)) = _
  rw [Fin.prod_univ_succ]
  simp [weight]

private theorem weight_middle {n} (b : Latent n) (j : Fin b.length) :
    weight (b.extendMiddle j) = b.partSize j * weight b := by
  classical
  change (∏ i : Fin b.length, (Nat.factorial
    (Function.update b.partSize j (b.partSize j + 1) i - 1) : ℝ)) = (b.partSize j : ℝ) *
    ∏ i : Fin b.length, (Nat.factorial (b.partSize i - 1) : ℝ)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (Nat.factorial
      (Function.update b.partSize j (b.partSize j + 1) i - 1) : ℝ)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => (Nat.factorial (b.partSize i - 1) : ℝ))
      (Finset.mem_univ j)]
  simp only [Function.update_self, Nat.add_sub_cancel]
  have hj := b.partSize_pos j
  have he : ∀ i ∈ Finset.univ.erase j,
      Function.update b.partSize j (b.partSize j + 1) i = b.partSize i := by
    intro i hi
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hprod := Finset.prod_congr rfl (fun i hi => congrArg
    (fun v : ℕ => (Nat.factorial (v - 1) : ℝ)) (he i hi))
  rw [hprod, ← mul_assoc]
  congr 1
  exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_of_gt hj)).symm

/-- Summing the unnormalized partition probabilities recovers the rising factorial. -/
theorem normalizing_identity (n : ℕ) (t : ℝ) :
    (∑ b : Latent n, weight b * t ^ b.length) = normalizer n t := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    change weight (OrderedFinpartition.atomic 0) * t ^ 0 = _
    simp [weight, normalizer]
  | succ n ih =>
    rw [← (OrderedFinpartition.extendEquiv n).sum_comp (fun b => weight b * t ^ b.length),
      Fintype.sum_sigma]
    simp only [OrderedFinpartition.extendEquiv_apply, Fintype.sum_option,
      OrderedFinpartition.extend_none, OrderedFinpartition.extend_some,
      OrderedFinpartition.extendLeft_length, OrderedFinpartition.extendMiddle_length,
      weight_left, weight_middle, pow_succ]
    have sizes (b : Latent n) : (∑ j, (b.partSize j : ℝ)) = n := by
      exact_mod_cast (by simpa using Fintype.card_congr b.equivSigma :
        ∑ j, b.partSize j = n)
    simp_rw [mul_assoc ( _ : ℝ) (weight _) _, ← Finset.sum_mul, sizes]
    simp only [normalizer, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last] at *
    rw [← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros
    ring

variable {n : ℕ} {Y : Type*} [Fintype Y]

theorem probability_law (A : Channel n Y) {t : ℝ} (ht : 0 < t) :
    (∀ y, 0 ≤ observed A t y) ∧ ∑ y, observed A t y = 1 := by
  have nz := (normalizer_pos n ht).ne'
  constructor
  · intro y
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (div_nonneg (mul_nonneg (weight_pos b).le (by positivity))
      (normalizer_pos n ht).le) (A.nonneg b y)
  · simp only [observed, Finset.sum_comm (γ := Y), ← Finset.mul_sum, A.total, mul_one]
    simp [law, ← Finset.sum_div, normalizing_identity, nz]

theorem coefficient_formula (A : Channel n Y) (y : Y) (k : ℕ) :
    (numerator A y).coeff k =
      ∑ b : Latent n, if b.length = k then weight b * A.readout b y else 0 := by
  simp [numerator, coeff_monomial, Finsupp.single_apply]

theorem coefficient_support (A : Channel n Y) (y : Y) {k : ℕ} (hk : n < k) :
    (numerator A y).coeff k = 0 := by
  rw [coefficient_formula]
  apply Finset.sum_eq_zero
  intro b _
  exact ite_eq_right (ne_of_lt (lt_of_le_of_lt b.length_le hk))

theorem observed_formula (A : Channel n Y) (y : Y) (t : ℝ) :
    observed A t y = (numerator A y).eval t / normalizer n t := by
  simp [observed, law, numerator, eval_finsetSum, eval_monomial, ← Finset.sum_div, div_mul_eq_mul_div,
    mul_right_comm]

theorem eval_pos (A : Channel n Y) {y : Y} (hy : possible A y) {t : ℝ} (ht : 0 < t) :
    0 < (numerator A y).eval t := by
  simp only [numerator, eval_finsetSum, eval_monomial]
  apply Finset.sum_pos'
  · exact fun b _ => mul_nonneg (mul_nonneg (weight_pos b).le (A.nonneg b y)) (by positivity)
  · obtain ⟨b, hb⟩ := hy
    exact ⟨b, Finset.mem_univ b, mul_pos (mul_pos (weight_pos b) hb) (by positivity)⟩

end ObservedEwens
