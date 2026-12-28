module

public import QuartetReplication.Laplace

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

omit finiteI finiteΩ in
theorem log_type_bound (k : K → ℕ) (a : K → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hs : ∑ x, a x = 1) (support : ∀ x, a x = 0 → k x = 0) :
    exp (∑ x, k x * log (a x)) * (↑(∑ x, k x).factorial : ℝ) ≤
      ∏ x, (↑(k x).factorial : ℝ) := by
  have mem : k ∈ univ.piAntidiag (∑ x, k x) :=
    mem_piAntidiag.mpr ⟨rfl, fun _ _ => mem_univ _⟩
  have h : (Nat.multinomial univ k : ℝ) * ∏ x, a x ^ k x ≤ 1 := by
    calc
      _ ≤ ∑ z ∈ univ.piAntidiag (∑ x, k x),
          (Nat.multinomial univ z : ℝ) * ∏ x, a x ^ z x := by
        apply single_le_sum _ mem
        exact fun z _ => mul_nonneg (by positivity)
          (prod_nonneg fun x _ => pow_nonneg (ha x) _)
      _ = _ := by rw [← sum_pow_eq_sum_piAntidiag, hs, one_pow]
  have e : exp (∑ x, k x * log (a x)) = ∏ x, a x ^ k x := by
    rw [exp_sum]
    refine prod_congr rfl fun x _ => ?_
    rcases (ha x).eq_or_lt with z | pos
    · simp [support x z.symm]
    rw [exp_natCast_mul, exp_log pos]
  rw [e, ← Nat.multinomial_spec, Nat.cast_mul, Nat.cast_prod]
  calc
    _ = ((Nat.multinomial univ k : ℝ) * ∏ x, a x ^ k x) *
        (∏ x, (↑(k x).factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (prod_nonneg fun _ _ => Nat.cast_nonneg _) h

omit finiteI finiteK finiteΩ in
theorem count_identity (Y : I → Ω → K) (h : List Ω) (i : I) (x : K) :
    tally Y i x h = hits Y i x h := by
  induction h with
  | nil => simp [tally, hits]
  | cons ω h ih =>
    by_cases he : Y i ω = x <;> simp [he, tally, hits, ih]

omit finiteI finiteΩ in
theorem hits_sum (Y : I → Ω → K) (h : List Ω) (i : I) :
    ∑ x, hits Y i x h = h.length := by
  induction h with
  | nil => simp [hits]
  | cons ω h ih => simp [hits, sum_add_distrib, ih]

omit finiteI finiteK finiteΩ in
theorem addOne_distribution (Y : I → Ω → Fin 3) (h : List Ω) (i : I) :
    (∀ x, 0 < addOne Y h i x) ∧ ∑ x, addOne Y h i x = 1 := by
  constructor
  · intro x
    unfold addOne
    positivity
  simp only [addOne, ← sum_div, sum_add_distrib, ← Nat.cast_sum, hits_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num
  positivity

omit finiteI finiteΩ in
theorem update_product (Y : I → Ω → K) (h : List Ω) (i : I) (ω : Ω) :
    (∏ x, (hits Y i x (ω :: h)).factorial) =
      (∏ x, (hits Y i x h).factorial) * (hits Y i (Y i ω) h + 1) := by
  have one (x : K) : (hits Y i x (ω :: h)).factorial =
      (hits Y i x h).factorial * (if Y i ω = x then hits Y i x h + 1 else 1) := by
    by_cases he : Y i ω = x
    · simp [hits, he, Nat.factorial_succ, Nat.mul_comm]
    simp [hits, he]
  simp_rw [one]
  rw [prod_mul_distrib]
  simp

omit finiteI finiteK finiteΩ in
theorem row_factorial (Y : I → Ω → Fin 3) (h : List Ω) (i : I) :
    exp (rowPrediction Y i h) * ((h.length + 2).factorial : ℝ) =
      2 * ∏ x, ((hits Y i x h).factorial : ℝ) := by
  induction h with
  | nil => norm_num [hits, rowPrediction, Nat.factorial]
  | cons ω h ih =>
    rw [rowPrediction, exp_add, exp_log ((addOne_distribution Y h i).1 _), addOne,
      List.length_cons, show h.length + 1 + 2 = h.length + 2 + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_prod, update_product, Nat.cast_mul,
      Nat.cast_prod, ← mul_assoc 2, ← ih]
    push_cast
    field_simp
    ring

end QuartetReplication
