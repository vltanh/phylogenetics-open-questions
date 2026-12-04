module

public import StairsTwo.Moments
import all StairsTwo.Defs

@[expose] public noncomputable section
namespace StairsTwo
open PowerSeries
open scoped PowerSeries BigOperators

abbrev Series := ℝ⟦X⟧

theorem mk_conv (a b : Coeff) : (mk (conv a b) : Series) = mk a * mk b := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [conv]

theorem conv_comm (a b : Coeff) (n : ℕ) : conv a b n = conv b a n := by
  have h : (mk (conv a b) : Series) = mk (conv b a) := by rw [mk_conv, mk_conv, mul_comm]
  simpa using congrArg (coeff n) h

theorem conv_eq_Ico {a b : Coeff} (ha : a 0 = 0) (hb : b 0 = 0) (n : ℕ) :
    conv a b n = ∑ i ∈ Finset.Ico 1 n, a i * b (n-i) := by
  unfold conv
  refine (Finset.sum_subset ?_ ?_).symm
  · intro i hi
    have hi' := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi hm
    have hi' := Finset.mem_range.mp hi
    have he : i = 0 ∨ i = n := by
      simp only [Finset.mem_Ico] at hm
      omega
    obtain h | h := he
    · simp [h, ha]
    · simp [h, hb]

theorem bilinear_swap (w : Toll) (hs : Symmetric w) (a b : Coeff) (n : ℕ) :
    bilinear w a b n = bilinear w b a n := by
  unfold bilinear
  rw [← reflected_sum (fun i => w i (n-i) * b i * a (n-i)) n]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  rw [show n-(n-i)=i by omega, hs (n-i) i]
  ring

theorem cat_eq (n : ℕ) : cat n = (catalan n : ℝ) := by
  rw [cat, ← Nat.cast_succ, div_eq_iff (by positivity : (↑(n+1) : ℝ) ≠ 0)]
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose, mul_comm (n+1) (catalan n)] at h
  exact_mod_cast h.symm

theorem tcoeff_pos (M : Model) {n : ℕ} (hn : 0 < n) : 0 < tcoeff M n := by
  cases M with
  | yule => simp [tcoeff, hn.ne']
  | uniform =>
      obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
      rw [tcoeff, if_neg (by omega), Nat.add_sub_cancel, cat_eq, ← uniform_total]
      exact Nat.cast_pos.mpr (total_pos Model.uniform hn)

@[simp] theorem tcoeff_zero (M : Model) : tcoeff M 0 = 0 := by simp [tcoeff]

def weightedFirst (M : Model) (w : Toll) (n : ℕ) := tcoeff M n * additiveMean M w n
def weightedSecond (M : Model) (w : Toll) (n : ℕ) := tcoeff M n * rawSecond M w n

@[simp] theorem weightedFirst_zero (M : Model) (w : Toll) : weightedFirst M w 0 = 0 := by
  simp [weightedFirst]
@[simp] theorem weightedSecond_zero (M : Model) (w : Toll) : weightedSecond M w 0 = 0 := by
  simp [weightedSecond]
@[simp] theorem weightedFirst_one (M : Model) (w : Toll) : weightedFirst M w 1 = 0 := by
  simp [weightedFirst, mean_at_leaf]
@[simp] theorem weightedSecond_one (M : Model) (w : Toll) : weightedSecond M w 1 = 0 := by
  simp [weightedSecond, rawSecond, average, allTrees, Tree.raw]

def splitDivisor (M : Model) (n : ℕ) : ℝ :=
  match M with | .uniform => 1 | .yule => (n-1 : ℕ)

private theorem weighted_prob (M : Model) (n i : ℕ) (hi : 0 < i) (hj : 0 < n-i) :
    (splitDivisor M n * tcoeff M n) * prob M n i = tcoeff M i * tcoeff M (n-i) := by
  have hn : 2 ≤ n := by omega
  cases M with
  | uniform =>
      have hcat (k : ℕ) : (cath k : ℝ) = cat k := by
        rw [cath, ← Nat.centralBinom_eq_two_mul_choose, ← catalan_eq_centralBinom_div, cat_eq]
      simp only [splitDivisor, one_mul, tcoeff, if_neg (by omega : n ≠ 0), if_neg hi.ne', if_neg hj.ne',
        prob, hcat]
      have hp : 0 < cat (n-1) := by
        have h := tcoeff_pos Model.uniform (n := n) (by omega)
        simpa [tcoeff, show n ≠ 0 by omega] using h
      field_simp
  | yule =>
      simp only [splitDivisor, prob, tcoeff, if_neg (by omega : n ≠ 0), if_neg hi.ne', if_neg hj.ne', mul_one]
      have hnon : ((↑(n-1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp

theorem first_coef_row (M : Model) (w : Toll) (n : ℕ) (hn : 2 ≤ n) :
    splitDivisor M n * weightedFirst M w n =
      2 * conv (tcoeff M) (weightedFirst M w) n + bilinear w (tcoeff M) (tcoeff M) n := by
  have hr : splitDivisor M n * weightedFirst M w n = ∑ i ∈ Finset.Ico 1 n,
      (weightedFirst M w i * tcoeff M (n-i) + tcoeff M i * weightedFirst M w (n-i) +
        w i (n-i)*tcoeff M i*tcoeff M (n-i)) := by
    conv_lhs => rw [weightedFirst, ← mul_assoc, mean_recurrence _ _ _ hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_Ico.mp hi
    rw [← mul_assoc, weighted_prob M n i (by omega) (by omega)]
    unfold weightedFirst splitValue
    ring
  rw [hr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← conv_eq_Ico (weightedFirst_zero M w) (tcoeff_zero M),
    ← conv_eq_Ico (tcoeff_zero M) (weightedFirst_zero M w),
    conv_comm (weightedFirst M w), bilinear]
  ring

theorem second_coef_row (M : Model) (w : Toll) (symm : Symmetric w) (n : ℕ) (hn : 2 ≤ n) :
    splitDivisor M n * weightedSecond M w n =
      2 * conv (tcoeff M) (weightedSecond M w) n +
      (2*conv (weightedFirst M w) (weightedFirst M w) n +
        4*bilinear w (weightedFirst M w) (tcoeff M) n +
        bilinear (fun a b => (w a b)^2) (tcoeff M) (tcoeff M) n) := by
  have hr : splitDivisor M n * weightedSecond M w n = ∑ i ∈ Finset.Ico 1 n,
      (weightedSecond M w i * tcoeff M (n-i) + tcoeff M i * weightedSecond M w (n-i) +
        2*(weightedFirst M w i * weightedFirst M w (n-i)) +
        2*(w i (n-i)*weightedFirst M w i*tcoeff M (n-i)) +
        2*(w i (n-i)*tcoeff M i*weightedFirst M w (n-i)) +
        (w i (n-i))^2*tcoeff M i*tcoeff M (n-i)) := by
    conv_lhs => rw [weightedSecond, ← mul_assoc, rawSecond_recurrence _ _ _ hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_Ico.mp hi
    rw [← mul_assoc, weighted_prob M n i (by omega) (by omega)]
    unfold weightedFirst weightedSecond
    ring
  rw [hr]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← conv_eq_Ico (weightedSecond_zero M w) (tcoeff_zero M),
    ← conv_eq_Ico (tcoeff_zero M) (weightedSecond_zero M w),
    ← conv_eq_Ico (weightedFirst_zero M w) (weightedFirst_zero M w), conv_comm (weightedSecond M w)]
  change _ + _ + _ + 2 * bilinear w (weightedFirst M w) (tcoeff M) n +
      2 * bilinear w (tcoeff M) (weightedFirst M w) n + bilinear (fun a b => (w a b)^2) (tcoeff M) (tcoeff M) n = _
  rw [bilinear_swap w symm (tcoeff M)]
  ring

end StairsTwo
