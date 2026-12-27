module

public import SplitRecall.Divergence

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


private theorem hellinger {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : 0 < a → 0 < b) :
    (√a - √b)^2 ≤ a * log (a/b) - a + b := by
  rcases ha.eq_or_lt with e|h
  · subst a; simp [sq_sqrt hb]
  have k := kl_term (sqrt_nonneg a) (sqrt_nonneg b) (fun _ => sqrt_pos.2 (s h))
  rw [log_div (sqrt_pos.2 h).ne' (sqrt_pos.2 (s h)).ne',log_sqrt h.le,log_sqrt hb] at k
  have g := mul_le_mul_of_nonneg_left k (sqrt_nonneg a)
  rw [← mul_assoc,← sq,sq_sqrt h.le] at g
  rw [log_div h.ne' (s h).ne']
  nlinarith [sq_sqrt hb,sq_sqrt h.le]

theorem avg_gap (hp : validLaw p) (hq : validLaw q) (s : supportedBy p q)
    (f : A → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (avg p f - avg q f)^2 ≤ relEntropy p q := by
  let g (x : A) := √(p x) - √(q x)
  let k (x : A) := (√(p x) + √(q x)) * (f x - 1/2)
  have a : (∑ x, g x ^ 2) ≤ relEntropy p q := by
    have l := sum_le_sum (s := univ) (fun i _ => hellinger (hp.1 i) (hq.1 i) (s _))
    simpa only [g,relEntropy,sum_add_distrib,sum_sub_distrib,hp.2,hq.2,sub_add_cancel] using l
  have b : (∑ x, k x ^ 2) ≤ 1 := by
    have le (i : A) : k i ^ 2 ≤ (p i + q i)/2 := by
      have h1 := (h i).1
      have h2 := (h i).2
      have v : (f i - 1/2)^2 ≤ 1/4 := by nlinarith
      unfold k
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans ?_
      nlinarith [sq_nonneg (√(p i) - √(q i)),sq_sqrt (hp.1 i),sq_sqrt (hq.1 i)]
    have l := sum_le_sum (s := univ) fun i _ => le i
    rw [← sum_div,sum_add_distrib,hp.2,hq.2] at l
    norm_num at l; exact l
  have e : ∑ i, g i * k i = avg p f - avg q f := by
    have id (i : A) : g i * k i = p i * f i - q i * f i - (p i - q i)/2 := by
      unfold g k
      rw [← mul_assoc,mul_comm (_ - _) (_ + _),← sq_sub_sq,sq_sqrt (hp.1 i),sq_sqrt (hq.1 i)]
      ring
    simp only [id,avg,sum_sub_distrib,← sum_div,hp.2,hq.2,sub_self,zero_div,sub_zero]
  rw [← e]
  exact (sum_mul_sq_le_sq_mul_sq _ g k).trans
    ((mul_le_mul_of_nonneg_left b (sum_nonneg fun _ _ => sq_nonneg _)).trans
      (by rwa [mul_one]))

end SplitRecall
