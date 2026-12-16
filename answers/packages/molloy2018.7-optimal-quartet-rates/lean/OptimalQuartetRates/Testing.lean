module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section

namespace OptimalQuartetRates
open Finset

theorem binary_lower {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x)
    (normP : (∑ x ∈ xs, p x) = 1) (normQ : (∑ x ∈ xs, q x) = 1) :
    (distributionAffinity xs p q)^2 / 4 ≤ (∑ x ∈ xs, min (p x) (q x)) / 2 := by
  have bound : (distributionAffinity xs p q)^2 ≤
      (∑ x ∈ xs, min (p x) (q x)) * ∑ x ∈ xs, (p x + q x) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul xs
      (fun x h => le_min (hp x h) (hq x h)) (fun x h => add_nonneg (hp x h) (hq x h))
    intro x hx
    rw [Real.sq_sqrt (mul_nonneg (hp x hx) (hq x hx))]
    rcases le_total (p x) (q x) with le | le
    · rw [min_eq_left le]
      nlinarith [sq_nonneg (p x)]
    · rw [min_eq_right le]
      nlinarith [sq_nonneg (q x)]
  rw [sum_add_distrib, normP, normQ] at bound
  linarith

theorem test_upper {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) :
    (∑ x ∈ xs with p x ≤ q x, p x) ≤ distributionAffinity xs p q := by
  unfold distributionAffinity
  rw [sum_filter]
  refine sum_le_sum fun x hx => ?_
  split
  · rename_i h
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left h (hp x hx))
  · exact Real.sqrt_nonneg _

theorem product_affinity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p q : ∀ i, α i → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i x, 0 ≤ q i x) :
    distributionAffinity Finset.univ (fun x : ∀ i, α i => ∏ i, p i (x i))
      (fun x => ∏ i, q i (x i)) =
      ∏ i, distributionAffinity Finset.univ (p i) (q i) := by
  unfold distributionAffinity
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← prod_mul_distrib]
  exact Real.sqrt_prod _ fun i _ => mul_nonneg (hp i _) (hq i _)

private lemma tilted_of_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    min a b = Real.sqrt (a*b) * Real.exp (-|Real.log (a/b)| / 2) := by
  have neg := Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr h)
  rw [min_eq_left h, abs_of_nonpos neg, neg_neg, Real.exp_half,
    Real.exp_log (div_pos ha hb), ← Real.sqrt_mul (mul_pos ha hb).le]
  rw [show (a*b)*(a/b) = a^2 by field_simp, Real.sqrt_sq ha.le]

private lemma tilted_min (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b = Real.sqrt (a*b) * Real.exp (-|Real.log (a/b)| / 2) := by
  rcases ha.eq_or_lt with h | pa
  · simp [← h, min_eq_left hb]
  rcases hb.eq_or_lt with h | pb
  · simp [← h, min_eq_right ha]
  rcases le_total a b with h | h
  · exact tilted_of_le a b pa pb h
  · rw [min_comm, mul_comm a b, Real.log_div pa.ne' pb.ne', abs_sub_comm,
      ← Real.log_div pb.ne' pa.ne']
    exact tilted_of_le b a pb pa h

theorem tilted_identity {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x) :
    (∑ x ∈ xs, min (p x) (q x)) / 2 =
      (∑ x ∈ xs, Real.sqrt (p x * q x) * Real.exp (-|Real.log (p x / q x)| / 2)) / 2 := by
  congr 1
  exact sum_congr rfl fun x hx => tilted_min _ _ (hp x hx) (hq x hx)

theorem tilted_lower {α : Type*} (xs middle : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x)
    (sub : middle ⊆ xs) (b c : ℝ)
    (central : ∀ x ∈ middle, |Real.log (p x / q x)| ≤ b)
    (mass : c * distributionAffinity xs p q ≤ distributionAffinity middle p q) :
    c * distributionAffinity xs p q * Real.exp (-b / 2) / 2 ≤
      (∑ x ∈ xs, min (p x) (q x)) / 2 := by
  rw [tilted_identity xs p q hp hq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (mul_le_mul_of_nonneg_right mass (Real.exp_pos _).le).trans ?_
  rw [distributionAffinity, sum_mul]
  exact (sum_le_sum (s := middle) fun x hx =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [central x hx]))
      (Real.sqrt_nonneg _)).trans
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)

theorem tilted_moment_lower {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x)
    (b : ℝ) (hb : 0 < b)
    (moment : (∑ x ∈ xs, Real.sqrt (p x * q x) * (Real.log (p x / q x))^2) ≤
      b^2 / 2 * distributionAffinity xs p q) :
    distributionAffinity xs p q * Real.exp (-b / 2) / 4 ≤
      (∑ x ∈ xs, min (p x) (q x)) / 2 := by
  let middle := xs.filter (fun x => |Real.log (p x / q x)| ≤ b)
  have sub : middle ⊆ xs := filter_subset _ _
  have central : ∀ x ∈ middle, |Real.log (p x / q x)| ≤ b :=
    fun _ h => (mem_filter.mp h).2
  have tail : b^2 * (distributionAffinity xs p q - distributionAffinity middle p q) ≤
      ∑ x ∈ xs, Real.sqrt (p x * q x) * (Real.log (p x / q x))^2 := by
    unfold middle distributionAffinity
    rw [sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    split
    · rw [sub_self, mul_zero]
      positivity
    · rename_i h
      rw [sub_zero, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ hb.le (not_le.mp h).le 2
  have mass : 1 / 2 * distributionAffinity xs p q ≤ distributionAffinity middle p q := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < b^2)
    linarith [tail.trans moment]
  linarith [tilted_lower xs middle p q hp hq sub b (1 / 2) central mass]

end OptimalQuartetRates
