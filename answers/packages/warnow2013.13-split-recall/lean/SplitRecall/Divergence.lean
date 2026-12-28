module

public import SplitRecall.Laws

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


theorem kl_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : 0 < a → 0 < b) :
    a - b ≤ a * log (a / b) := by
  rcases ha.eq_or_lt with e|h
  · subst a; simp [hb]
  have v := s h
  have x := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos v h)) h.le
  rw [log_div v.ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at x
  rw [log_div h.ne' v.ne']
  linarith

theorem kl_nonneg (hp : validLaw p) (hq : validLaw q) (s : supportedBy p q) :
    0 ≤ relEntropy p q := by
  have z := sum_le_sum (s := univ) fun i _ => kl_term (hp.1 i) (hq.1 i) (s i)
  rwa [sum_sub_distrib,hp.2,hq.2,sub_self] at z

theorem kl_self (p : A → ℝ) : relEntropy p p = 0 := by
  apply sum_eq_zero
  intro a _
  by_cases e : p a = 0 <;> simp [e]

private theorem log_sum {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (s : supportedBy a b) :
    (∑ i, a i) * log ((∑ i, a i) / (∑ i, b i)) ≤
      ∑ i, a i * log (a i / b i) := by
  have nn := sum_nonneg (s := univ) fun i _ => ha i
  rcases nn.eq_or_lt with e|pos
  · rw [← e,zero_mul]
    apply le_of_eq
    symm
    apply sum_eq_zero
    intro i _
    have le := single_le_sum (s := univ) (f := a) (fun j _ => ha j) (mem_univ i)
    rw [le_antisymm (le.trans_eq e.symm) (ha i),zero_mul]
  have pp : 0 < ∑ i, b i := by
    by_contra! n
    apply pos.not_ge
    apply sum_nonpos
    intro i _
    exact le_of_not_gt fun h => (s i h).not_ge ((single_le_sum
      (f := b) (fun j _ => hb j) (mem_univ i)).trans n)
  let r := (∑ i, a i) / (∑ i, b i)
  have pr : 0 < r := div_pos pos pp
  have k (i : I) : a i * log r + (a i - b i * r) ≤ a i * log (a i / b i) := by
    rcases (ha i).eq_or_lt with e|h
    · rw [← e]; simp [mul_nonneg (hb i) pr.le]
    have v := s i h
    have t := kl_term h.le (mul_nonneg v.le pr.le) (fun _ => mul_pos v pr)
    rw [log_div h.ne' (mul_pos v pr).ne',log_mul v.ne' pr.ne'] at t
    rw [log_div h.ne' v.ne']
    linarith
  have z := sum_le_sum (s := univ) fun i _ => k i
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
    show (∑ i, b i) * r = ∑ i, a i from mul_div_cancel₀ _ pp.ne',sub_self,add_zero] at z
  exact z

theorem kl_mix (hu : validLaw u) (hk : ∀ i, validLaw (K i)) (hl : ∀ i, validLaw (L i))
    (s : ∀ i, supportedBy (K i) (L i)) :
    relEntropy (mix u K) (mix u L) ≤ avg u (fun i => relEntropy (K i) (L i)) := by
  unfold relEntropy avg
  simp only [mul_sum]
  rw [sum_comm (f := fun i a => u i * (K i a * log (K i a / L i a)))]
  apply sum_le_sum
  intro a _
  have hh : supportedBy (fun i => u i * K i a) (fun i => u i * L i a) := by
    intro i h
    exact mul_pos (pos_of_mul_pos_left h ((hk i).1 a))
      (s i a (pos_of_mul_pos_right h (hu.1 i)))
  refine (log_sum (fun i => mul_nonneg (hu.1 i) ((hk i).1 a))
    (fun i => mul_nonneg (hu.1 i) ((hl i).1 a)) hh).trans_eq ?_
  apply sum_congr rfl
  intro i _
  by_cases e : u i = 0
  · simp [e]
  rw [mul_div_mul_left _ _ e,mul_assoc]

theorem kl_equiv (e : B ≃ A) (p q : A → ℝ) : relEntropy (p ∘ e) (q ∘ e) = relEntropy p q :=
  Fintype.sum_equiv e _ _ fun _ => rfl

theorem kl_pair {f g : B → ℝ} (hp : validLaw p) (hf : validLaw f)
    (sp : supportedBy p q) (sf : supportedBy f g) :
    relEntropy (pairLaw p f) (pairLaw q g) = relEntropy p q + relEntropy f g := by
  have e (z : A × B) : pairLaw p f z * log (pairLaw p f z / pairLaw q g z) =
      pairLaw p f z * (log (p z.1 / q z.1) * 1) +
      pairLaw p f z * (1 * log (f z.2 / g z.2)) := by
    simp only [pairLaw]
    rcases (hp.1 z.1).eq_or_lt with h|a
    · simp [← h]
    rcases (hf.1 z.2).eq_or_lt with h|b
    · simp [← h]
    rw [mul_div_mul_comm,log_mul (div_pos a (sp _ a)).ne' (div_pos b (sf _ b)).ne']
    ring
  unfold relEntropy
  simp only [e,sum_add_distrib]
  rw [show ∀ g, (∑ i, pairLaw p f i * g i) = avg (pairLaw p f) g from fun _ => rfl]
  change avg (pairLaw p f) (fun z => log (p z.1 / q z.1) * 1) +
    avg (pairLaw p f) (fun z => 1 * log (f z.2 / g z.2)) = _
  rw [avg_pair p f (fun x => log (p x / q x)) (fun _ => 1),
    avg_pair p f (fun _ => 1) (fun x => log (f x / g x)),avg_const hp,avg_const hf,mul_one,one_mul]
  rfl

theorem kl_product [DecidableEq I] (hk : ∀ i, validLaw (K i)) (s : ∀ i, supportedBy (K i) (L i)) :
    relEntropy (productLaw K) (productLaw L) = ∑ i, relEntropy (K i) (L i) := by
  have e (y : I → A) :
      productLaw K y * log (productLaw K y / productLaw L y) =
        ∑ i, productLaw K y * log (K i (y i) / L i (y i)) := by
    rw [← mul_sum]
    by_cases zero : productLaw K y = 0
    · simp [zero]
    have h (i : I) : 0 < K i (y i) := lt_of_le_of_ne ((hk i).1 _) fun k =>
      zero (prod_eq_zero (mem_univ i) k.symm)
    unfold productLaw
    rw [← prod_div_distrib,log_prod (fun i _ => (div_pos (h i) (s i _ (h i))).ne')]
  unfold relEntropy
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => avg_coord K hk i (fun a => log (K i a / L i a))

end SplitRecall
