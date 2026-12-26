import CompleteCoverage.Laws

namespace CompleteCoverage

universe u v
open scoped BigOperators
variable {α : Type u} [DecidableEq α] [Fintype α]

@[simp] theorem bernoulli_const (p : ℝ) (m : ℕ) (a : ℝ) :
    bernoulliExpectation p m (fun _ => a) = a := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [bernoulliExpectation, ih]; ring

theorem bernoulli_add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    bernoulliExpectation p m (fun k => f k + g k) =
      bernoulliExpectation p m f + bernoulliExpectation p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [bernoulliExpectation, ih]; ring

theorem bernoulli_smul (p : ℝ) (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    bernoulliExpectation p m (fun k => a * f k) =
      a * bernoulliExpectation p m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [bernoulliExpectation, ih]; ring

theorem bernoulli_mono (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ)
    (f g : ℕ → ℝ) (h : ∀ k, f k ≤ g k) :
    bernoulliExpectation p m f ≤ bernoulliExpectation p m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
      exact add_le_add (mul_le_mul_of_nonneg_left (ih f g h) (by linarith [hp.2]))
        (mul_le_mul_of_nonneg_left (ih _ _ (fun k => h (k+1))) hp.1)

theorem bernoulli_mean (p : ℝ) (m : ℕ) :
    bernoulliExpectation p m (fun k => (k : ℝ)) = m*p := by
  induction m with
  | zero => simp [bernoulliExpectation]
  | succ m ih =>
      have he : bernoulliExpectation p m (fun k => ((k+1 : ℕ) : ℝ)) = m*p+1 := by
        simp only [Nat.cast_add, Nat.cast_one]
        rw [bernoulli_add, ih, bernoulli_const]
      rw [bernoulliExpectation, ih, he]
      push_cast
      ring

theorem bernoulli_second (p : ℝ) (m : ℕ) :
    bernoulliExpectation p m (fun k => (k : ℝ)^2) = (m*p)^2+m*p*(1-p) := by
  induction m with
  | zero => simp [bernoulliExpectation]
  | succ m ih =>
      have he : (fun k : ℕ => ((k+1 : ℕ) : ℝ)^2) =
          (fun k : ℕ => (k : ℝ)^2 + 2*(k : ℝ) + 1) := by
        funext k; push_cast; ring
      rw [bernoulliExpectation, ih, he, bernoulli_add, bernoulli_add,
        bernoulli_smul, ih, bernoulli_mean, bernoulli_const]
      push_cast
      ring

theorem bernoulli_variance (p : ℝ) (m : ℕ) :
    bernoulliExpectation p m (fun k => ((k : ℝ)-m*p)^2) = m*p*(1-p) := by
  have he : (fun k : ℕ => ((k : ℝ)-m*p)^2) =
      (fun k : ℕ => (k : ℝ)^2 + (-2*m*p)*(k : ℝ) + (m*p)^2) := by
    funext k; ring
  rw [he, bernoulli_add, bernoulli_add, bernoulli_smul, bernoulli_second,
    bernoulli_mean, bernoulli_const]
  ring

/-- A direct finite Chebyshev calculation for a strict-majority bootstrap. -/
theorem majority_low_bound (m : ℕ) (hm : 0 < m) (p ε : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hε : 0 < ε) (hsep : p ≤ 1/2-ε) :
    majoritySupport m p ≤ 1/(4*m*ε^2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < ((m : ℝ)*ε)^2 := sq_pos_of_pos (mul_pos hm' hε)
  have point : ∀ k : ℕ, (if m < 2*k then (1 : ℝ) else 0) ≤
      ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2 := by
    intro k
    by_cases h : m < 2*k
    · rw [if_pos h]
      apply (le_div_iff₀ hd).2
      have hk : (m : ℝ) < 2*(k : ℝ) := by exact_mod_cast h
      have hmp := mul_le_mul_of_nonneg_left hsep hm'.le
      have hg : m*ε ≤ (k : ℝ)-m*p := by nlinarith [hmp]
      have hs := (sq_le_sq₀ (le_of_lt (mul_pos hm' hε))
        (le_trans (le_of_lt (mul_pos hm' hε)) hg)).2 hg
      simpa using hs
    · rw [if_neg h]
      exact div_nonneg (sq_nonneg _) (le_of_lt hd)
  have hb := bernoulli_mono p hp m _ _ point
  have he : (fun k : ℕ => ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2) =
      (fun k : ℕ => (1/((m : ℝ)*ε)^2)*((k : ℝ)-m*p)^2) := by
    funext k; ring
  rw [he, bernoulli_smul, bernoulli_variance] at hb
  have hv : m*p*(1-p) ≤ m/4 := by
    have hpv : p*(1-p) ≤ (1 : ℝ)/4 := by nlinarith [sq_nonneg (p-1/2)]
    have hv0 := mul_le_mul_of_nonneg_left hpv hm'.le
    nlinarith [hv0]
  have heq : (1/((m : ℝ)*ε)^2)*(m/4) = 1/(4*m*ε^2) := by
    field_simp [ne_of_gt hm', ne_of_gt hε]
    <;> ring
  calc
    majoritySupport m p ≤ (1/((m : ℝ)*ε)^2)*(m*p*(1-p)) := hb
    _ ≤ (1/((m : ℝ)*ε)^2)*(m/4) :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (one_div_pos.mpr hd))
    _ = _ := heq

theorem majority_high_bound (m : ℕ) (hm : 0 < m) (p ε : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hε : 0 < ε) (hsep : 1/2+ε ≤ p) :
    1-majoritySupport m p ≤ 1/(4*m*ε^2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < ((m : ℝ)*ε)^2 := sq_pos_of_pos (mul_pos hm' hε)
  let f : ℕ → ℝ := fun k => if m < 2*k then 1 else 0
  have point : ∀ k : ℕ, 1-f k ≤
      ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2 := by
    intro k
    by_cases h : m < 2*k
    · simp only [f, if_pos h, sub_self]
      exact div_nonneg (sq_nonneg _) (le_of_lt hd)
    · simp only [f, if_neg h, sub_zero]
      apply (le_div_iff₀ hd).2
      have hk : 2*(k : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_not_gt h)
      have hmp := mul_le_mul_of_nonneg_left hsep hm'.le
      have hg : m*ε ≤ m*p-(k : ℝ) := by nlinarith [hmp]
      have hs := (sq_le_sq₀ (le_of_lt (mul_pos hm' hε))
        (le_trans (le_of_lt (mul_pos hm' hε)) hg)).2 hg
      nlinarith [hs]
  have hb := bernoulli_mono p hp m _ _ point
  have hf : bernoulliExpectation p m (fun k => 1-f k) =
      1-majoritySupport m p := by
    have he : (fun k => 1-f k) = (fun k => 1+(-1)*f k) := by funext k; ring
    rw [he, bernoulli_add, bernoulli_const, bernoulli_smul]
    change 1+(-1)*majoritySupport m p = _
    ring
  have he : (fun k : ℕ => ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2) =
      (fun k : ℕ => (1/((m : ℝ)*ε)^2)*((k : ℝ)-m*p)^2) := by
    funext k; ring
  rw [hf, he, bernoulli_smul, bernoulli_variance] at hb
  have hv : m*p*(1-p) ≤ m/4 := by
    have hpv : p*(1-p) ≤ (1 : ℝ)/4 := by nlinarith [sq_nonneg (p-1/2)]
    have hv0 := mul_le_mul_of_nonneg_left hpv hm'.le
    nlinarith [hv0]
  calc
    1-majoritySupport m p ≤ (1/((m : ℝ)*ε)^2)*(m*p*(1-p)) := hb
    _ ≤ (1/((m : ℝ)*ε)^2)*(m/4) :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (one_div_pos.mpr hd))
    _ = 1/(4*m*ε^2) := by field_simp [ne_of_gt hm', ne_of_gt hε] <;> ring

noncomputable def Law.mix (P Q : Law α) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) : Law α :=
  Law.ofFunction (Sum.elim P.tree Q.tree)
    (Sum.elim (fun i => a*P.weight i) (fun j => (1-a)*Q.weight j))
    (by intro i; cases i with
        | inl i => exact mul_nonneg ha.1 (P.nonneg i)
        | inr i => exact mul_nonneg (by linarith [ha.2]) (Q.nonneg i))
    (by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          ← Finset.mul_sum, P.total, Q.total]; ring)
    (by intro i; cases i with
        | inl i => exact P.valid i
        | inr i => exact Q.valid i)
    (by intro i; cases i with
        | inl i => exact P.full i
        | inr i => exact Q.full i)

theorem Law.mix_expect (P Q : Law α) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (f : Tree α → ℝ) :
    (P.mix Q a ha).expect f = a*P.expect f+(1-a)*Q.expect f := by
  rw [Law.mix, Law.ofFunction_expect]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  unfold Law.expect
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem Law.mix_observe (P Q : Law α) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (w : (α → Bool) → ℝ) (f : (α → Bool) → Tree α → ℝ) :
    (P.mix Q a ha).observe w f = a*P.observe w f+(1-a)*Q.observe w f := by
  unfold Law.observe
  simp_rw [Law.mix_expect]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro keep _
  ring

/-- Two indistinguishable full-data laws can always be moved to opposite sides
of the majority threshold by adding the same valid tree mixture. -/
theorem center_gap (ph pl : ℝ) (hph : 0 ≤ ph ∧ ph ≤ 1)
    (hpl : 0 ≤ pl ∧ pl ≤ 1) (g : ℝ) (hg : ph-pl=g) :
    0 ≤ 1-(ph+pl)/2 ∧ 1-(ph+pl)/2 ≤ 1 ∧
    (ph+(1-(ph+pl)/2))/2 = 1/2+g/4 ∧
    (pl+(1-(ph+pl)/2))/2 = 1/2-g/4 := by
  constructor
  · linarith [hph.2,hpl.2]
  constructor
  · linarith [hph.1,hpl.1]
  constructor <;> linarith

end CompleteCoverage
