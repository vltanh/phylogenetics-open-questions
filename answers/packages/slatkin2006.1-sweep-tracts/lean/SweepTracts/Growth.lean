module

public import SweepTracts.RapidDefs
public import SweepTracts.Fixation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


/-- `lem:growth` Mean proportion bound for either class. -/
theorem class_growth (n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w)
    (c : Bool) (k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range (n+1), offspringLaw n w k i * proportion n c i)
      ≤ w * proportion n c k := by
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hw' : 0 < w := by linarith
  have hm : 0 < w-1 := by linarith
  cases c <;> simp [offspringLaw,proportion,← mul_div_assoc,← Finset.sum_div,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,offspring_sum,offspring_mean]
  · apply div_le_div_of_nonneg_right _ h₀.le
    have he : (n:ℝ)-n*share n w k = n*((n:ℝ)-k)/(n+(w-1)*k) := by
      unfold share
      field_simp
      ring
    rw [he,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ w*(n+(w-1)*k) by
      nlinarith [mul_nonneg (mul_nonneg hw'.le hm.le) (Nat.cast_nonneg (α := ℝ) k)])
      (sub_nonneg.mpr hk')]
  · apply div_le_div_of_nonneg_right _ h₀.le
    unfold share
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (show 0 ≤ w*(k:ℝ) by positivity)
      (show 0 ≤ (w-1)*(k:ℝ) by positivity)]

variable {Ω : Type*} [Fintype Ω]
variable (n B : ℕ) (w : ℝ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ)
variable (hn : 0 < n) (hw : 1 < w) (h : countLaw n B w μ K)

include hn h in
/-- `lem:growth` Probability of fixation from the path law. -/
theorem path_fixation : ∑ o, fixedWeight n μ K o = generation n w B n := by
  have he (t : ℕ) (ht : t ≤ B) (f : ℕ → ℝ) :
      ∑ o, μ o * f (K o (B-t)) = countMean n w t f := by
    induction t generalizing f with
    | zero =>
      rw [initial_count n w hn]
      simp [h.2.2.1,← Finset.sum_mul,h.2.1]
    | succ t ih =>
      have hh := h.2.2.2.2 (B-(t+1)) (B-t) (by omega) (by omega) (fun _ => 1) f
      simp only [mul_one,show B-(t+1)+1=B-t by omega] at hh
      rw [hh,count_step,← ih (by omega)]
  simpa [countMean,fixedWeight,mul_ite] using he B le_rfl (fun i => if i=n then 1 else 0)

include hn hw h in
/-- `lem:growth` Local growth from a rare class. -/
theorem descendant_bound (c : Bool) (r : ℝ) (hr : 0 ≤ r)
    (i j : ℕ) (hi : i ≤ B) (hj : j ≤ i) :
    ∑ o, μ o * (if proportion n c (K o i) ≤ r then 1 else 0) * proportion n c (K o j)
      ≤ w^(i-j) * r := by
  let F (a : ℕ) : ℝ := if proportion n c a ≤ r then 1 else 0
  have hw' : 0 < w := by linarith
  suffices hs : ∀ l ≤ i, ∑ o, μ o * F (K o i) * proportion n c (K o (i-l)) ≤ w^l * r by
    simpa [show i-(i-j)=j by omega,F] using hs (i-j) (by omega)
  intro l hl
  induction l with
  | zero =>
    rw [pow_zero,one_mul,← one_mul r,← h.2.1,Finset.sum_mul,Nat.sub_zero]
    refine Finset.sum_le_sum fun o _ => ?_
    unfold F
    split
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (by assumption) (h.1 o)
    · simpa using mul_nonneg (h.1 o) hr
  | succ l ih =>
    rw [h.2.2.2.2 (i-(l+1)) i (by omega) hi F (proportion n c),pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) hw'.le)
    rw [Finset.mul_sum,show i-(l+1)+1=i-l by omega]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [mul_left_comm w]
    have hf : 0 ≤ F (K o i) := by unfold F; split <;> norm_num
    exact mul_le_mul_of_nonneg_left
      (class_growth n w hn hw c _ (h.2.2.2.1 o _ (by omega))) (mul_nonneg (h.1 o) hf)

include hn hw h in
private theorem rare_pair (m : ℕ) (c : Bool) (r u : ℝ) (hr : 0 ≤ r) (hu : 0 < u)
    (i j : ℕ) (hi : i ≤ B) :
    ∑ o, μ o * rareThenLarge n m r u (K o) c i j ≤ w^(2*m) * r / u := by
  have hw' : 0 < w := by linarith
  by_cases he : j ≤ i ∧ i ≤ j+2*m
  · rw [le_div_iff₀ hu,Finset.sum_mul]
    refine le_trans ?_ (le_trans (descendant_bound n B w μ K hn hw h c r hr i j hi he.1)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw.le (by omega)) hr))
    refine Finset.sum_le_sum fun o _ => ?_
    have hx : 0 ≤ proportion n c (K o j) := by
      have hp : (K o j:ℝ) ≤ n := by exact_mod_cast h.2.2.2.1 o j (by omega)
      cases c <;> simp [proportion] <;> exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    have hμ := h.1 o
    by_cases ha : proportion n c (K o i) ≤ r
    · by_cases hb : u < proportion n c (K o j)
      · simpa [rareThenLarge,he.1,he.2,ha,hb] using mul_le_mul_of_nonneg_left hb.le hμ
      · simpa [rareThenLarge,he.1,he.2,ha,hb] using mul_nonneg hμ hx
    simp [rareThenLarge,ha]
  · have he' (o) : rareThenLarge n m r u (K o) c i j = 0 := ite_eq_right fun hh => he ⟨hh.1,hh.2.1⟩
    simp only [he',mul_zero,Finset.sum_const_zero]
    positivity

include hn hw h in
/-- `lem:growth` Expected number of violations of frequency regularity. -/
theorem irregular_probability (m : ℕ) (r u : ℝ) (hr : 0 ≤ r) (hu : 0 < u) :
    ∑ o, μ o * violations n B m r u (K o) ≤ outlierBound B m w r u := by
  have he : (∑ o, μ o * violations n B m r u (K o)) =
      ∑ c : Bool, ∑ i ∈ Finset.range (B+1), ∑ j ∈ Finset.range (B+1),
        ∑ o, μ o * rareThenLarge n m r u (K o) c i j := by
    simp only [violations, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [he]
  refine le_trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i hi =>
    Finset.sum_le_sum fun j _ => rare_pair n B w μ K hn hw h m c r u hr hu i j
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) ?_
  simp [outlierBound]
  exact le_of_eq (by ring)


end SweepTracts
