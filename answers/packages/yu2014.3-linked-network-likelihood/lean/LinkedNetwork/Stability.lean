module

public import LinkedNetwork.Likelihood
public import LinkedNetwork.Boxes

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v : ℕ} {l x u : Settings n b v} {α : Type} {K J : Op α}

/-- `lem:average` Increasing nonnegative weights perturbs a unit average by at most the added mass fraction. -/
theorem Proof.average {α : Type} (T : Finset α) (a c f : α → ℝ) (ha : ∀ i ∈ T, 0 ≤ a i)
    (h : ∀ i ∈ T, a i ≤ c i) (hp : 0 < ∑ i ∈ T, a i)
    (hf : ∀ i ∈ T, f i ∈ Set.Icc (0:ℝ) 1) :
    |(∑ i ∈ T, c i * f i) / (∑ i ∈ T, c i) - (∑ i ∈ T, a i * f i) / (∑ i ∈ T, a i)| ≤
       1 - (∑ i ∈ T, a i) / (∑ i ∈ T, c i) := by
  have hc := sum_le_sum h
  have hq := hp.trans_le hc
  let y := (∑ i ∈ T, a i * f i) / (∑ i ∈ T, a i)
  have hy : 0 ≤ y := div_nonneg
    (sum_nonneg (fun i hi => mul_nonneg (ha i hi) (hf i hi).1)) hp.le
  have hz : y ≤ 1 := (div_le_one hp).mpr (sum_le_sum fun i hi =>
    mul_le_of_le_one_right (ha i hi) (hf i hi).2)
  have hy' : (∑ i ∈ T, a i) * y = ∑ i ∈ T, a i * f i := mul_div_cancel₀ _ hp.ne'
  have a1 := mul_nonneg (sub_nonneg.mpr hc) hy
  have a2 := mul_le_of_le_one_right (sub_nonneg.mpr hc) hz
  have b1 := sum_le_sum (s := T) (fun i hi =>
    mul_le_mul_of_nonneg_right (h i hi) (hf i hi).1)
  have b2 := sum_le_sum (s := T) (fun i hi =>
    mul_le_of_le_one_right (sub_nonneg.mpr (h i hi)) (hf i hi).2)
  simp only [sub_mul, sum_sub_distrib] at b2
  rw [one_sub_div hq.ne', div_sub' hq.ne', abs_div, abs_of_pos hq]
  apply div_le_div_of_nonneg_right _ hq.le
  change |(∑ i ∈ T, c i * f i) - (∑ i ∈ T, c i) * y| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma clock_order (e : enclosed l x u) : clock l.dna ≤ clock x.dna ∧ clock x.dna ≤ clock u.dna :=
  ⟨sum_le_sum fun i _ => (e.2.1 i).1, sum_le_sum fun i _ => (e.2.1 i).2⟩

lemma mean_order (e : enclosed l x u) (i : Fin v) (p : Vertex v) :
    mean l i p ≤ mean x i p ∧ mean x i p ≤ mean u i p := by
  obtain ⟨a,c⟩ := clock_order e
  obtain ⟨d,f⟩ := e.2.2.1 i p
  exact ⟨mul_le_mul a d (l.nonneg _ _) (clock_pos _).le,
    mul_le_mul c f (x.nonneg _ _) (clock_pos _).le⟩

lemma event_fixed {D E : Scheme n b} (h : D.pos = E.pos) (f : Place → Prop) :
    event D f = event E f := by
  cases D
  cases E
  simp only at h
  subst_vars
  rfl

lemma jump_bound (e : enclosed l x u) (f : Place → Prop) {F : State n → ℝ}
    (hF : unitPay F) (S : State n) :
    |jump x.dna f F S - jump l.dna f F S| ≤ drift l u := by
  have h := Proof.average univ (rate l.dna) (rate x.dna)
    (fun a => F (event x.dna f a S)) (fun i _ => rate_nonneg _ i)
    (fun i _ => (e.2.1 i).1) (clock_pos _) (fun i _ => hF _)
  simp only [jump,draw,event_fixed e.1]
  exact h.trans (sub_le_sub_left (div_le_div_of_nonneg_left (clock_pos _).le
    (clock_pos _) (clock_order e).2) _)

lemma power_bound {d : ℝ} (hK : Law K) (hJ : Law J)
    (h : ∀ F, unitPay F → ∀ s, |K F s - J F s| ≤ d)
    {F : α → ℝ} (hF : unitPay F) (m : ℕ) (s : α) :
    |steps K m F s - steps J m F s| ≤ m * d := by
  induction m generalizing s with
  | zero => simp [steps]
  | succ m ih =>
    have q := (Proof.contract hK ((hK.iter m).unit hF) ih).2 s
    have t := h _ ((hJ.iter m).unit hF) s
    have r := (abs_sub_le _ _ _).trans (add_le_add q t)
    simpa only [steps, Nat.cast_add,Nat.cast_one,add_mul,one_mul] using r

lemma coeff_mono {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) (k : ℕ) :
    coeff a k ≤ coeff c k :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ ha h k) (by positivity)

lemma coeff_succ (c : ℝ) (k : ℕ) : (k+1:ℝ) * coeff c (k+1) = c * coeff c k := by
  have hn : ((k:ℝ)+1) ≠ 0 := by positivity
  simp only [coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

lemma growth {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) (k : ℕ) :
    coeff c (k+1) - coeff a (k+1) ≤ (c-a) * coeff c k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    have e := mul_le_mul_of_nonneg_left ih ha
    have z := mul_le_mul_of_nonneg_right h
      (mul_nonneg (sub_nonneg.mpr h) (coeff_nonneg (ha.trans h) k))
    apply le_of_mul_le_mul_left _ (show 0 < ((k+1:ℕ) : ℝ)+1 by positivity)
    rw [mul_sub,coeff_succ,coeff_succ]
    have r := coeff_succ c k
    push_cast
    nlinarith [congrArg (fun y => (c-a)*y) r]

/-- `lem:mean` The additional mass fraction in a truncated exponential series is at most the mean increment. -/
theorem Proof.mean_cost {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c) (m : ℕ) :
    1 - (∑ i ∈ range (m+1), coeff a i) / (∑ i ∈ range (m+1), coeff c i) ≤ c-a := by
  have hp := start_positive (ha.trans h) m
  rw [one_sub_div hp.ne',div_le_iff₀ hp, ← sum_sub_distrib, sum_range_succ']
  have b := sum_le_sum (s := range m) (fun i _ => growth ha h i)
  rw [← Finset.mul_sum] at b
  rw [show coeff c 0 - coeff a 0 = 0 from by simp [coeff],add_zero,sum_range_succ]
  exact b.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (coeff_nonneg (ha.trans h) m)) (sub_nonneg.mpr h))

end
end LinkedNetwork
