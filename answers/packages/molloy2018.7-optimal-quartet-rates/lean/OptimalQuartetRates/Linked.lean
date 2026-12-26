module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section

namespace OptimalQuartetRates

open Real Finset

theorem common_component {α : Type*} (xs : Finset α) (p q shared : α → ℝ)
    (a : ℝ) (ha : 0 ≤ a)
    (hn : ∀ x ∈ xs, 0 ≤ shared x)
    (hnorm : (∑ x ∈ xs, shared x) = 1)
    (hp : ∀ x ∈ xs, a * shared x ≤ p x)
    (hq : ∀ x ∈ xs, a * shared x ≤ q x) :
    a ≤ distributionAffinity xs p q := by
  calc
    _ = ∑ x ∈ xs, a * shared x := by rw [← mul_sum, hnorm, mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have nonneg := mul_nonneg ha (hn x hx)
      exact le_sqrt_of_sq_le (by
        rw [sq]
        exact mul_le_mul (hp x hx) (hq x hx) nonneg (nonneg.trans (hp x hx)))

private lemma singleBound (p q b : ℝ) (hb : 0 < b) (hp : b ≤ p) (hq : b ≤ q) :
    (p + q - 2 * sqrt (p*q)) * (4*b) ≤ |p-q|^2 := by
  have sp := Real.sq_sqrt (hb.le.trans hp)
  have sq := Real.sq_sqrt (hb.le.trans hq)
  have low : 4*b ≤ (sqrt p + sqrt q)^2 := by
    calc
      _ = (sqrt b + sqrt b)^2 := by nlinarith [Real.sq_sqrt hb.le]
      _ ≤ _ := by gcongr
  have eq : p + q - 2 * sqrt (p*q) = (sqrt p - sqrt q)^2 := by
    rw [Real.sqrt_mul (hb.le.trans hp)]
    nlinarith
  rw [eq, sq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left low (sq_nonneg (sqrt p - sqrt q)))
  rw [← mul_pow, mul_comm (sqrt p - sqrt q), ← sq_sub_sq, sp, sq]

theorem quadratic_affinity {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (b : ℝ) (hb : 0 < b)
    (hnormP : (∑ x ∈ xs, p x) = 1) (hnormQ : (∑ x ∈ xs, q x) = 1)
    (hp : ∀ x ∈ xs, b ≤ p x) (hq : ∀ x ∈ xs, b ≤ q x) :
    1 - distributionAffinity xs p q ≤
      (∑ x ∈ xs, |p x - q x|) ^ 2 / (8 * b) := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ∑ x ∈ xs, (p x + q x - 2 * sqrt (p x * q x)) * (4*b) := by
      rw [← sum_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, hnormP, hnormQ]
      unfold distributionAffinity
      ring
    _ ≤ ∑ x ∈ xs, |p x - q x| ^ 2 :=
      sum_le_sum fun x hx => singleBound _ _ _ hb (hp x hx) (hq x hx)
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)

theorem exact_oracle_bound (f : ℝ) (m : ℕ) (pCorrect : Fin 3 → ℝ)
    (h : (∑ i : Fin 3, pCorrect i) ≤ 1) :
    (2/3) * Real.exp (-2*f*(m : ℝ)) ≤
      ((∑ i : Fin 3, (1 - pCorrect i)) / 3) * Real.exp (-2*f*(m : ℝ)) := by
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

theorem linked_ceiling {α : Type*} (xs : Finset α) (p q shared : α → ℝ) (f : ℝ)
    (hn : ∀ x ∈ xs, 0 ≤ shared x)
    (hnorm : (∑ x ∈ xs, shared x) = 1)
    (hp : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ p x)
    (hq : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ q x) :
    -Real.log (distributionAffinity xs p q) ≤ 2*f := by
  have h := common_component xs p q shared (Real.exp (-2*f)) (exp_pos _).le hn hnorm hp hq
  have lower := Real.log_le_log (exp_pos _) h
  rw [Real.log_exp] at lower
  linarith

theorem linked_projection {α β : Type*} (xs : Finset α) (ys : Finset β)
    (p q : α × β → ℝ) (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u) :
    distributionAffinity (xs ×ˢ ys) p q ≤
      distributionAffinity xs (fun x => ∑ y ∈ ys, p (x,y)) (fun x => ∑ y ∈ ys, q (x,y)) := by
  unfold distributionAffinity
  rw [sum_product]
  apply sum_le_sum
  intro x _
  rw [Real.sqrt_mul (sum_nonneg (fun y _ => hp (x,y)))]
  simp_rw [Real.sqrt_mul (hp _)]
  exact Real.sum_sqrt_mul_sqrt_le ys (fun y => hp (x,y)) (fun y => hq (x,y))

theorem linked_quadratic {α : Type*} (xs : Finset α) (p q shared : α → ℝ)
    (f b : ℝ) (hb : 0 < b)
    (hn : ∀ x ∈ xs, 0 ≤ shared x)
    (hnorm : (∑ x ∈ xs, shared x) = 1)
    (hnormP : (∑ x ∈ xs, p x) = 1) (hnormQ : (∑ x ∈ xs, q x) = 1)
    (commonP : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ p x)
    (commonQ : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ q x)
    (hp : ∀ x ∈ xs, b ≤ p x) (hq : ∀ x ∈ xs, b ≤ q x) :
    -Real.log (distributionAffinity xs p q) ≤ 2 * f^2 * Real.exp (2*f) / b := by
  let a := Real.exp (-2*f)
  let A := distributionAffinity xs p q
  have lower : a ≤ A := common_component xs p q shared a (exp_pos _).le hn hnorm commonP commonQ
  have pos : 0 < A := (exp_pos _).trans_le lower
  have l1 : (∑ x ∈ xs, |p x - q x|) ≤ 4 * f := by
    calc
      _ ≤ ∑ x ∈ xs, (p x + q x - (2 * a) * shared x) := by
        refine sum_le_sum fun x hx => ?_
        unfold a
        rw [abs_le]
        constructor <;> linarith [commonP x hx, commonQ x hx]
      _ = 2 * (1 - a) := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hnormP, hnormQ, hnorm]
        ring
      _ ≤ _ := by
        unfold a
        linarith [Real.add_one_le_exp (-2*f)]
  have gap : 1 - A ≤ 2 * f^2 / b := by
    refine (quadratic_affinity xs p q b hb hnormP hnormQ hp hq).trans ?_
    have h := pow_le_pow_left₀ (sum_nonneg (s := xs) (fun x _ => abs_nonneg (p x - q x))) l1 2
    exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 8*b)).trans_eq (by ring)
  change -Real.log A ≤ _
  calc
    _ ≤ A⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    _ = (1 - A) / A := by field_simp
    _ ≤ (2 * f^2 / b) / A := div_le_div_of_nonneg_right gap pos.le
    _ ≤ (2 * f^2 / b) / a := div_le_div_of_nonneg_left (by positivity) (exp_pos _) lower
    _ = _ := by
      unfold a
      rw [neg_mul, Real.exp_neg, div_inv_eq_mul]
      ring

end OptimalQuartetRates
