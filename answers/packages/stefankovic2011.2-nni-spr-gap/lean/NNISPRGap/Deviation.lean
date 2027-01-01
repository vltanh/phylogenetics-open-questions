module

public import NNISPRGap.Union
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

private theorem chernoff_single {X : Type} [Fintype X] {n : ℕ} (q : Scale n)
    {p : Distribution X} (hp : pmf p) (N : ℕ) (A : X → Prop) {t b : ℝ}
    (ht : |t| ≤ 1) (h : chance p A * (t+t^2) - b ≤ -q.s / (10000000000*n)) :
    chance (iid p N) (fun d => (N:ℝ)*b ≤ t*tally A d) ≤ singleTail q N := by
  refine (chernoff hp N A ht b).trans ?_
  rw [singleTail, Real.exp_le_exp]
  simpa only [← mul_div_assoc, mul_neg] using
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)

theorem split_tail {X R : Type} [Fintype X] {D : Classes X R} {n : ℕ} (q : Scale n)
    (N : ℕ) {p : Distribution X} (hp : centered D q p) (i : R) :
    chance (iid p N) (fun d => (N:ℝ)*q.s/10000 < |tally (D.A i) d - N*q.s*D.w i|) ≤
    2 * singleTail q N := by
  let t : ℝ := 1/100000
  let b₁ := t * (q.s * D.w i + q.s/10000)
  let b₂ := -t * (q.s * D.w i - q.s/10000)
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hp.2.1 i)
  have hbound : chance p (D.A i) ≤ 2 * q.s := by
    linarith only [hhi, mul_le_mul_of_nonneg_left (D.range i).2 q.spos.le, q.spos]
  have hcost : -t*q.s/20000 + 2*q.s*t^2 ≤ -q.s/(10000000000*n) := by
    calc
      _ ≤ -q.s/10000000000 := by
        unfold t
        linarith only [q.spos]
      _ ≤ _ := by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left q.spos.le (by norm_num)
          (by linarith only [(scale_bounds q).1]))
  have hu : chance p (D.A i) * (t+t^2) - b₁ ≤ -t*q.s/20000 + 2*q.s*t^2 := by
    unfold b₁ t
    linarith only [hhi, hbound]
  have hl : chance p (D.A i) * (-t+(-t)^2) - b₂ ≤ -t*q.s/20000 + 2*q.s*t^2 := by
    unfold b₂ t
    linarith only [hlo, hbound]
  have hplus := chernoff_single q hp.1 N (D.A i) (t := t) (b := b₁)
    (by norm_num [t]) (hu.trans hcost)
  have hminus := chernoff_single q hp.1 N (D.A i) (t := -t) (b := b₂)
    (by norm_num [t]) (hl.trans hcost)
  have hprob := iid_pmf hp.1 N
  rw [two_mul]
  refine (chance_mono hprob ?_).trans ((chance_or hprob _ _).trans (add_le_add hplus hminus))
  intro d hd
  rcases lt_abs.mp hd with h | h
  · left
    unfold b₁ t
    linarith only [h]
  · right
    unfold b₂ t
    linarith only [h]

theorem other_tail {X R : Type} [Fintype X] {D : Classes X R} {n : ℕ} (q : Scale n)
    (N : ℕ) {p : Distribution X} (hp : centered D q p) :
    chance (iid p N) (fun d => (N:ℝ)*q.s/(10000*n) < tally (other D) d) ≤
    singleTail q N := by
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le (scale_bounds q).1
  have hcost : chance p (other D) * (1/2 + (1/2)^2) - q.s/(20000*n) ≤
      -q.s/(10000000000*n) := by
    calc
      _ ≤ -q.s/(80000*n) := by
        have hb := hp.2.2
        field_simp at hb ⊢
        linarith only [hb]
      _ ≤ _ := by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left q.spos.le (by positivity)
          (by linarith only [hn]))
  refine (chance_mono (iid_pmf hp.1 N) ?_).trans
    (chernoff_single q hp.1 N (other D) (t := 1/2) (b := q.s/(20000*n)) (by norm_num) hcost)
  intro d hd
  field_simp at hd ⊢
  linarith only [hd]

end NNISPRGap
