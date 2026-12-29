module

public import MissingGG.Defs

@[expose] public section
namespace MissingGG
open scoped BigOperators

theorem word_count_le : ∀ {n : ℕ} (w : Words n), wordCount w ≤ n := by
  intro n
  induction n with
  | zero => intro w; simp [wordCount]
  | succ n ih =>
    rintro ⟨b, w⟩
    have hw := ih w
    cases b <;> simp only [wordCount, Bool.false_eq_true, if_false, if_true] <;> omega

theorem word_weight_total (p : List ℝ) : ∑ w : Words p.length, wordWeight p w = 1 := by
  induction p with
  | nil => simp [Words, wordWeight] <;> rfl
  | cons x xs ih =>
    change (∑ w : Bool × Words xs.length,
      (if w.1 then x else 1-x) * wordWeight xs w.2) = 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [← Finset.mul_sum, ih] <;> ring

theorem word_weight_nonneg (p : List ℝ) (hp : ∀ x ∈ p, 0 ≤ x ∧ x ≤ 1) :
    ∀ w : Words p.length, 0 ≤ wordWeight p w := by
  induction p with
  | nil => intro w; simp [wordWeight]
  | cons x xs ih =>
    have hx := hp x (by simp)
    have hxs : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1 := fun a ha => hp a (by simp [ha])
    rintro ⟨b, w⟩
    have hw := ih hxs w
    cases b
    · exact mul_nonneg (sub_nonneg.mpr hx.2) hw
    · exact mul_nonneg hx.1 hw

/-- The dynamic-program coefficients equal the full 2^n outcome sum. -/
theorem coeff_eq_enumeration (p : List ℝ) (k : ℕ) :
    coeff p k = ∑ w : Words p.length,
      wordWeight p w * (if wordCount w = k then 1 else 0) := by
  induction p generalizing k with
  | nil => cases k <;> simp [coeff, Words, wordWeight, wordCount] <;> change (1 : ℝ) = ↑(1 : ℕ)
           norm_num
  | cons x xs ih =>
    cases k with
    | zero =>
      change (1-x) * coeff xs 0 = ∑ w : Bool × Words xs.length,
        ((if w.1 then x else 1-x) * wordWeight xs w.2) *
          (if (if w.1 then 1 else 0) + wordCount w.2 = 0 then 1 else 0)
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ih]
      simp [Finset.mul_sum, mul_assoc]
    | succ k =>
      change (1-x) * coeff xs (k+1) + x * coeff xs k =
        ∑ w : Bool × Words xs.length,
          ((if w.1 then x else 1-x) * wordWeight xs w.2) *
            (if (if w.1 then 1 else 0) + wordCount w.2 = k+1 then 1 else 0)
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ih, ih]
      simp [Finset.mul_sum, mul_assoc, Nat.add_comm, add_comm]

theorem count_expectation_exact (p : List ℝ) (f : ℕ → ℝ) :
    countExpectation p f =
      ∑ w : Words p.length, wordWeight p w * f (wordCount w) := by
  classical
  unfold countExpectation
  simp_rw [coeff_eq_enumeration, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have hm : wordCount w ∈ Finset.range (p.length + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (word_count_le w))
  rw [Finset.sum_eq_single (wordCount w)]
  · simp
  · intro b hb hne
    simp [Ne.symm hne]
  · exact fun hh => False.elim (hh hm)

theorem coeff_total (p : List ℝ) :
    ∑ k ∈ Finset.range (p.length + 1), coeff p k = 1 := by
  have he := count_expectation_exact p (fun _ => 1)
  simpa [countExpectation, word_weight_total] using he

theorem coeff_nonneg (p : List ℝ) (hp : ∀ x ∈ p, 0 ≤ x ∧ x ≤ 1) (k : ℕ) :
    0 ≤ coeff p k := by
  rw [coeff_eq_enumeration]
  apply Finset.sum_nonneg
  intro w _
  apply mul_nonneg (word_weight_nonneg p hp w)
  split_ifs <;> norm_num

/-- This is the exact entropy term used by the implementation. -/
theorem count_entropy_exact (p : List ℝ) (ε : ℝ) :
    countExpectation p (fun k => h ((k : ℝ) + ε)) =
      ∑ w : Words p.length, wordWeight p w * h ((wordCount w : ℝ) + ε) :=
  count_expectation_exact p _

/-- Averaging conditional count expectations preserves shared-parameter
dependence. No product of marginal posterior site probabilities is used. -/
theorem mixture_count_expectation {I : Type*} [Fintype I]
    (ρ : I → ℝ) (p : I → List ℝ) (f : ℕ → ℝ) :
    (∑ i, ρ i * countExpectation (p i) f) =
      ∑ i, ρ i * ∑ w : Words (p i).length, wordWeight (p i) w * f (wordCount w) := by
  simp_rw [count_expectation_exact]

/-- Two sites with a shared Bernoulli parameter in {0,1}, each with weight
one half, are not two independent Bernoulli(1/2) sites. -/
theorem posterior_average_is_not_product :
    ((1/2 : ℝ) * coeff [0,0] 1 + (1/2 : ℝ) * coeff [1,1] 1) = 0 ∧
      coeff [(1/2 : ℝ), (1/2 : ℝ)] 1 = 1/2 := by
  norm_num [coeff]

/-- Triangular coefficient count of the sequential DP, with linear storage. -/
theorem dp_triangle (n : ℕ) :
    2 * (∑ s ∈ Finset.range (n+1), s) = n * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

end MissingGG
