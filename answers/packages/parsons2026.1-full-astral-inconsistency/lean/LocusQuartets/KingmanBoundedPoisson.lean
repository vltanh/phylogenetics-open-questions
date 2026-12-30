module

public import LocusQuartets.KingmanBoundedClock

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal

variable {f g : Test} (N : Capacity) (t : ℝ≥0)

def load := (N.val.choose 2 : ℝ) * (t : ℝ)

def weight (k : ℕ) := Real.exp (-load N t) * (load N t)^k / k.factorial

def average (f : Test) : ℝ := ∑' k, weight N t k * f k

theorem weight_sum : HasSum (weight N t) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨load N t, by unfold load; positivity⟩

theorem weight_nonneg (k : ℕ) : 0 ≤ weight N t k := by unfold weight load; positivity

theorem average_sum (hf : Probability f) :
    HasSum (fun k => weight N t k * f k) (average N t f) := by
  apply Summable.hasSum
  refine (weight_sum N t).summable.of_norm_bounded fun k => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg N t _) (hf k).1)]
  exact mul_le_of_le_one_right (weight_nonneg N t _) (hf k).2

theorem average_unit (hf : Probability f) :
    0 ≤ average N t f ∧ average N t f ≤ 1 :=
  ⟨tsum_nonneg fun k => mul_nonneg (weight_nonneg _ _ _) (hf k).1,
    hasSum_le (fun k => mul_le_of_le_one_right (weight_nonneg _ _ _) (hf k).2)
      (average_sum N t hf) (weight_sum N t)⟩

theorem average_le (hf : Probability f) (hg : Probability g) (h : f ≤ g) :
    average N t f ≤ average N t g :=
  hasSum_le (fun k => mul_le_mul_of_nonneg_left (h k) (weight_nonneg _ _ _))
    (average_sum N t hf) (average_sum N t hg)

theorem average_const (c : ℝ) : average N t (fun _ => c) = c := by
  simpa only [average,one_mul] using ((weight_sum N t).mul_right c).tsum_eq

theorem average_pos (hf : Probability f) (k : ℕ) (hw : 0 < weight N t k) (h : 0 < f k) :
    0 < average N t f :=
  (mul_pos hw h).trans_le ((average_sum N t hf).summable.le_tsum k
    (fun j _ => mul_nonneg (weight_nonneg _ _ _) (hf j).1))

theorem prob_prod (hf : Probability f) (hg : Probability g) :
    Probability (fun k => f k * g k) :=
  fun k => ⟨mul_nonneg (hf k).1 (hg k).1,
    (mul_le_of_le_one_right (hf k).1 (hg k).2).trans (hf k).2⟩

/-- An increasing and a decreasing test of the same clock count have
nonpositive covariance. -/
theorem average_opposite (hf : Probability f) (hg : Probability g)
    (hfi : Monotone f) (hgd : Antitone g) :
    average N t (fun k => f k * g k) ≤ average N t f * average N t g := by
  have hf' := average_sum N t hf
  have hg' := average_sum N t hg
  have hfg := average_sum N t (prob_prod hf hg)
  have hw := weight_sum N t
  have ht (i : ℕ) :
      f i * g i + average N t (fun k => f k * g k) ≤
        f i * average N t g + average N t f * g i := by
    have h := hasSum_le
      (hf := ((hw.mul_right (f i*g i)).add hfg))
      (hg := ((hg'.mul_left (f i)).add (hf'.mul_right (g i))))
    rw [one_mul] at h
    apply h
    intro j
    have hm : f i * g i + f j * g j ≤ f i * g j + f j * g i := by
      rcases le_total i j with h|h
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hfi h)) (sub_nonneg.mpr (hgd h))]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hfi h)) (sub_nonneg.mpr (hgd h))]
    linarith [mul_le_mul_of_nonneg_left hm (weight_nonneg N t j)]
  have h := hasSum_le
    (hf := hfg.add (hw.mul_right (average N t (fun k => f k * g k))))
    (hg := (hf'.mul_right (average N t g)).add (hg'.mul_left (average N t f)))
  have he := h (fun i => by linarith [mul_le_mul_of_nonneg_left (ht i) (weight_nonneg N t i)])
  linarith

theorem avoid_power_unit (m : ℕ) : Probability (fun k => (1-active N m)^k) := by
  have hx := sub_nonneg.mpr (active_unit N m).2
  exact fun k => ⟨pow_nonneg hx _, pow_le_one₀ hx (sub_le_self _ (active_unit N m).1)⟩

theorem average_avoid_power (m : ℕ) (hm : m ≤ N.val) :
    average N t (fun k => (1-active N m)^k) = Real.exp (-((m.choose 2 : ℝ)*(t:ℝ))) := by
  let q := 1-active N m
  have h := (NormedSpace.expSeries_div_hasSum_exp (load N t*q)).mul_left (Real.exp (-load N t))
  have hr : load N t * active N m = (m.choose 2 : ℝ)*(t:ℝ) := by
    rw [load, mul_right_comm, active_eq hm, visibleFraction_rate N.property]
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -load N t + load N t*q =
    -((m.choose 2 : ℝ)*(t:ℝ)) by rw [← hr]; unfold q; ring] at h
  apply HasSum.tsum_eq
  exact h.congr_fun fun k => by unfold weight q; rw [mul_pow]; ring

end LocusQuartets.Kingman.Bounded
