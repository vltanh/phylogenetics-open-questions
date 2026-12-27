module

public import CoupledQuartets.Affinity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace CoupledQuartets


lemma coordinate_bound {x y a : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : (n:ℝ) ≤ a * y) :
    x^n ≤ y^n * Real.exp (2 * (a * (√y * √x) - n)) := by
  by_cases h0 : y = 0
  · rw [h0,mul_zero] at hn
    have e : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    simp [e,h0]
  have pos : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
  have sp := Real.sqrt_pos.mpr pos
  let r := √x / √y
  have rp : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) sp.le
  have up : r ≤ Real.exp (r-1) := by
    simpa using Real.add_one_le_exp (r-1)
  have ey : y * r = √y * √x := by
    dsimp [r]
    field_simp
    rw [Real.sq_sqrt hy,mul_comm]
  have ex : x = y * r ^ 2 := by
    dsimp [r]
    rw [div_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
    field_simp
  have le : n * r ≤ a * (√y * √x) := by
    rw [← ey,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn rp
  calc
    x^n = (y * r^2)^n := congrArg (· ^ n) ex
    _ = y^n * (r^n)^2 := by rw [mul_pow,pow_right_comm]
    _ ≤ y^n * (Real.exp (r-1)^n)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg rp _) (pow_le_pow_left₀ rp up _) _) (pow_nonneg hy _)
    _ = y^n * Real.exp (2 * (n * (r-1))) := by
      rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
      norm_num
    _ ≤ y^n * Real.exp (2 * (a * (√y * √x) - n)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hy _)
      exact Real.exp_le_exp.mpr (by linarith)

variable {q : ℕ} {p b : CFTable q} {I J : Set (CFTable q)} {c : Counts q} {n : ℕ}

lemma score_pos (hp : isCF p) {a : ℝ} (hc : capacity p c a) : 0 < score c p := by
  refine Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => ?_
  rcases (hp.1 k i).eq_or_lt with e|h
  · have hn := hc k i
    rw [← e,mul_zero] at hn
    have eq : c k i = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    rw [eq,pow_zero]
    exact zero_lt_one
  · exact pow_pos h _

theorem score_bound {q n : ℕ} (p b : CFTable q) (c : Counts q) (a : ℝ)
    (hp : isCF p) (hb : isCF b) (hc : capacity p c a)
    (ht : rowTotal c n) :
    score c b ≤ score c p * Real.exp (2 * (a * affinity p b - q * (n:ℝ))) := by
  let t (k : Fin q) (i : Resolution) := 2 * (a * (√(p k i) * √(b k i)) - c k i)
  have total : ∑ k, ∑ i, t k i = 2 * (a * affinity p b - q * (n:ℝ)) := by
    unfold rowTotal at ht
    simp only [t,← Finset.mul_sum,Finset.sum_sub_distrib,← Nat.cast_sum,ht,
      affinity,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_id]
  rw [← total]
  unfold score
  simp only [Real.exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ => Finset.prod_nonneg fun i _ => pow_nonneg (hb.1 k i) _)
    (fun k _ => Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hb.1 k i) _) (fun i _ => ?_))
  exact coordinate_bound (hb.1 k i) (hp.1 k i) (hc k i)

theorem score_separates {q n : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty) (hcj : ∀ b ∈ J, isCF b)
    (c : Counts q) (ht : rowTotal c n) (a : ℝ) (hc : capacity p c a)
    (gap : ∀ b ∈ J, a * affinity p b < q * (n:ℝ)) : profile J c < score c p := by
  obtain ⟨b,hb,hbest,_⟩ := profile_attained J hj hnj c
  rw [← hbest]
  refine (score_bound p b c a hp (hcj b hb) hc ht).trans_lt ?_
  have lt := Real.exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) (sub_neg.mpr (gap b hb)))
  exact mul_lt_of_lt_one_right (score_pos hp hc) lt

theorem finite_witness {q n : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty) (hcj : ∀ b ∈ J, isCF b)
    (gap : ∀ b ∈ J, ((n:ℝ)+2) * affinity p b < q * (n:ℝ)) :
    ∃ c : Counts q, rowTotal c n ∧ profile J c < score c p := by
  obtain ⟨c,ht,hc⟩ := rounded_counts p hp n
  exact ⟨c,ht,score_separates p J hp hj hnj hcj c ht _ hc gap⟩

end CoupledQuartets
