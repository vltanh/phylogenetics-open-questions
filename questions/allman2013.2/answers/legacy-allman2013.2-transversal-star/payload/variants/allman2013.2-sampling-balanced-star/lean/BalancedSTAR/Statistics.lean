import BalancedSTAR.Defs

namespace BalancedSTAR

open scoped BigOperators

section FiniteMeans

variable {Ω : Type*} [Fintype Ω]

theorem mean_add (p f g : Ω → ℝ) :
    mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p f g : Ω → ℝ) :
    mean p (fun x => f x - g x) = mean p f - mean p g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_smul (p f : Ω → ℝ) (c : ℝ) :
    mean p (fun x => c * f x) = c * mean p f := by
  simp [mean, Finset.mul_sum, mul_left_comm, mul_assoc]

theorem mean_const (p : Ω → ℝ) (hp : ∑ x, p x = 1) (c : ℝ) :
    mean p (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, hp, one_mul]

theorem mean_sum {I : Type*} [Fintype I] (p : Ω → ℝ) (f : I → Ω → ℝ) :
    mean p (fun x => ∑ i, f i x) = ∑ i, mean p (f i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_nonneg (p f : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ mean p f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (hf x))

theorem mean_mono (p f g : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (h : ∀ x, f x ≤ g x) :
    mean p f ≤ mean p g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x))

theorem risk_expansion (p f : Ω → ℝ) (hp : ∑ x, p x = 1) (μ : ℝ) :
    risk p f μ = mean p (fun x => f x ^ 2) - 2 * μ * mean p f + μ ^ 2 := by
  calc
    risk p f μ = mean p (fun x => f x ^ 2 - (2 * μ) * f x + μ ^ 2) := by
      unfold risk
      congr 1
      funext x
      ring
    _ = _ := by rw [mean_add, mean_sub, mean_smul, mean_const p hp]

/-- Exact squared-error decomposition for averaging representatives. -/
theorem risk_decomposition (q f : Ω → ℝ) (hq : ∑ x, q x = 1) (μ : ℝ) :
    risk q f μ = (mean q f - μ) ^ 2 + risk q f (mean q f) := by
  rw [risk_expansion q f hq μ, risk_expansion q f hq (mean q f)]
  ring

theorem averaging_risk_le (q f : Ω → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (μ : ℝ) :
    (mean q f - μ) ^ 2 ≤ risk q f μ := by
  have hn : 0 ≤ risk q f (mean q f) :=
    mean_nonneg q _ hq0 (fun x => sq_nonneg _)
  rw [risk_decomposition q f hq1 μ]
  linarith

/-- The sharp distribution-free variance bound for an interval. -/
theorem interval_variance_bound (p f : Ω → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (lo hi : ℝ) (h : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    risk p f (mean p f) ≤ (hi - lo) ^ 2 / 4 := by
  have hs : mean p (fun x => f x ^ 2) ≤
      (lo + hi) * mean p f - lo * hi := by
    have hh : ∀ x, f x ^ 2 ≤ (lo + hi) * f x - lo * hi := by
      intro x
      nlinarith [mul_nonneg (sub_nonneg.mpr (h x).1) (sub_nonneg.mpr (h x).2)]
    have hm := mean_mono p _ _ hp0 hh
    simpa only [mean_sub, mean_smul, mean_const p hp1] using hm
  rw [risk_expansion p f hp1]
  nlinarith [sq_nonneg (mean p f - (lo + hi) / 2)]

end FiniteMeans

section TwoStage

variable {G X : Type*} [Fintype G] [Fintype X]

theorem swap_mean (p : G → ℝ) (q : X → ℝ) (f : G → X → ℝ) :
    mean p (fun g => mean q (f g)) =
      mean q (fun x => mean p (fun g => f g x)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro g hg
  ring

/-- Fixed selector weights preserve a common marginal target for arbitrary designs. -/
theorem common_target (p : G → ℝ) (q : X → ℝ) (f : G → X → ℝ)
    (hq : ∑ x, q x = 1) (μ : ℝ)
    (h : ∀ x, mean p (fun g => f g x) = μ) :
    mean p (fun g => mean q (f g)) = μ := by
  rw [swap_mean]
  simp_rw [h]
  exact mean_const q hq μ

/-- Applied to every linear contrast, this is covariance domination. -/
theorem two_stage_risk_identity (p : G → ℝ) (q : X → ℝ)
    (f : G → X → ℝ) (hq : ∑ x, q x = 1) (μ : ℝ) :
    mean p (fun g => risk q (f g) μ) =
      risk p (fun g => mean q (f g)) μ +
      mean p (fun g => risk q (f g) (mean q (f g))) := by
  simp_rw [risk_decomposition q _ hq μ]
  rw [mean_add]
  rfl

theorem two_stage_risk_le (p : G → ℝ) (q : X → ℝ)
    (f : G → X → ℝ) (hp : ∀ g, 0 ≤ p g)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (μ : ℝ) :
    risk p (fun g => mean q (f g)) μ ≤ mean p (fun g => risk q (f g) μ) := by
  apply mean_mono p _ _ hp
  intro g
  exact averaging_risk_le q (f g) hq0 hq1 μ

end TwoStage

section LocusWeights

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- No identical-distribution hypothesis is used. Cross-centered moments vanish. -/
theorem weighted_second_moment (p : Ω → ℝ) (w : I → ℝ) (z : I → Ω → ℝ)
    (hcross : ∀ i j, i ≠ j → mean p (fun x => z i x * z j x) = 0) :
    mean p (fun x => (∑ i, w i * z i x) ^ 2) =
      ∑ i, w i ^ 2 * mean p (fun x => z i x ^ 2) := by
  have expand : ∀ x, (∑ i, w i * z i x) ^ 2 =
      ∑ i, ∑ j, (w i * w j) * (z i x * z j x) := by
    intro x
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [expand, mean_sum, mean_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp only [pow_two]
  · intro j hj hji
    rw [hcross i j (Ne.symm hji), mul_zero]
  · simp

/-- Finite Chebyshev certificate, in a division-free form. -/
theorem tail_second_moment (p z : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * (∑ x, p x * ind (ε ≤ |z x|)) ≤ mean p (fun x => z x ^ 2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : ε ≤ |z x|
  · have hs : ε ^ 2 ≤ z x ^ 2 := by
      have hm := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg (z x)) hε)
      nlinarith [sq_abs (z x)]
    simpa [ind, h, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hs (hp x)
  · simp [ind, h, mul_nonneg (hp x) (sq_nonneg (z x))]

theorem weighted_tail_bound (p : Ω → ℝ) (w : I → ℝ)
    (z : I → Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (v : ℝ)
    (hcross : ∀ i j, i ≠ j → mean p (fun x => z i x * z j x) = 0)
    (hvar : ∀ i, mean p (fun x => z i x ^ 2) ≤ v)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * (∑ x, p x * ind (ε ≤ |∑ i, w i * z i x|)) ≤
      v * ∑ i, w i ^ 2 := by
  calc
    _ ≤ mean p (fun x => (∑ i, w i * z i x) ^ 2) :=
      tail_second_moment p _ hp ε hε
    _ = ∑ i, w i ^ 2 * mean p (fun x => z i x ^ 2) :=
      weighted_second_moment p w z hcross
    _ ≤ ∑ i, w i ^ 2 * v :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _))
    _ = v * ∑ i, w i ^ 2 := by rw [← Finset.sum_mul]; ring

/-- Equal normalized locus weights minimize the universal variance upper bound. -/
theorem equal_weight_optimal (w : I → ℝ) (hw : ∑ i, w i = 1)
    (hn : 0 < Fintype.card I) :
    1 / (Fintype.card I : ℝ) ≤ ∑ i, w i ^ 2 := by
  have hnR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  have hn0 : (Fintype.card I : ℝ) ≠ 0 := ne_of_gt hnR
  have hs : 0 ≤ ∑ i, (w i - 1 / (Fintype.card I : ℝ)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have he : (∑ i, (w i - 1 / (Fintype.card I : ℝ)) ^ 2) =
      (∑ i, w i ^ 2) - 1 / (Fintype.card I : ℝ) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hw]
    field_simp [hn0] <;> ring
  rw [he] at hs
  linarith

end LocusWeights

section Simultaneous

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

theorem finite_union_bound (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (events : J → Ω → Prop) :
    mean p (fun x => ind (∃ j, events j x)) ≤
      ∑ j, mean p (fun x => ind (events j x)) := by
  classical
  rw [← mean_sum]
  apply mean_mono p _ _ hp
  intro x
  by_cases h : ∃ j, events j x
  · obtain ⟨j, hj⟩ := h
    have hi : ind (events j x) ≤ ∑ k, ind (events k x) :=
      Finset.single_le_sum (f := fun k => ind (events k x))
        (fun k _ => by unfold ind; split_ifs <;> norm_num)
        (Finset.mem_univ j)
    simpa [ind, hj, show ∃ k, events k x from ⟨j, hj⟩] using hi
  · simp only [ind, if_neg h]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

theorem simultaneous_tail_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p : Ω → ℝ) (w : I → ℝ) (z : J → I → Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (v : ℝ)
    (hcross : ∀ j i k, i ≠ k → mean p (fun x => z j i x * z j k x) = 0)
    (hvar : ∀ j i, mean p (fun x => z j i x ^ 2) ≤ v)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ε ^ 2 * mean p (fun x => ind (∃ j, ε ≤ |∑ i, w i * z j i x|)) ≤
      (Fintype.card J : ℝ) * v * ∑ i, w i ^ 2 := by
  calc
    _ ≤ ε ^ 2 * ∑ j, mean p (fun x => ind (ε ≤ |∑ i, w i * z j i x|)) :=
      mul_le_mul_of_nonneg_left
        (finite_union_bound p hp (fun j x => ε ≤ |∑ i, w i * z j i x|))
        (sq_nonneg ε)
    _ = ∑ j, ε ^ 2 * mean p (fun x => ind (ε ≤ |∑ i, w i * z j i x|)) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ j : J, v * ∑ i, w i ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact weighted_tail_bound p w (z j) hp v (hcross j) (hvar j) ε hε
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- Entrywise error below half a strict rooted-triple gap preserves that comparison. -/
theorem triple_gap_preserved (dAB dAC mAB mAC δ ε : ℝ)
    (hgap : mAB + δ ≤ mAC) (hε : 2 * ε < δ)
    (hAB : |dAB - mAB| ≤ ε) (hAC : |dAC - mAC| ≤ ε) :
    dAB < dAC := by
  have h1 := (abs_le.mp hAB).2
  have h2 := (abs_le.mp hAC).1
  linarith

end Simultaneous

end BalancedSTAR
