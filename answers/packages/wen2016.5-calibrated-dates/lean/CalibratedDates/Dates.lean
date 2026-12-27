module

public import CalibratedDates.Correction

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {V : Type*} {d β ρ : ℝ}

theorem clipped (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) (hb : 0 < β) (k : ℕ) :
    (clip d)^[k] (β*t) = report β d k t := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, report, Nat.cast_zero, zero_mul, sub_zero]
    exact (max_eq_right (mul_nonneg hb.le ht)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, clip, report, report, Nat.cast_succ]
    simp only [max_def]
    split_ifs <;> linarith

theorem downward (hd : 0 < d) {t : ℝ} (ht : 0 < t) (h1 : β < 1)
    (k : ℕ) : 0 ≤ report β d k t ∧ report β d k t < t ∧
      ∃ m, ∀ i ≥ m, report β d i t = 0 := by
  obtain ⟨m,hm⟩ := exists_nat_ge (β*t/d)
  refine ⟨le_max_left _ _, max_lt ht ?_, m, fun i hi => max_eq_left ?_⟩
  · exact lt_of_le_of_lt (sub_le_self _ (by positivity)) (mul_lt_of_lt_one_left ht h1)
  · exact sub_nonpos.mpr ((div_le_iff₀ hd).mp (hm.trans (Nat.cast_le.mpr hi)))

theorem preserves_order (d : ℝ) (hb : 0 < β) (k : ℕ) {s t : ℝ} (h : s ≤ t) :
    report β d k s ≤ report β d k t :=
  max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left h hb.le) le_rfl)

theorem test_shift (hd : 0 < d) (v : V) (k : ℕ) :
    zeroTest v ∘ (dates d)^[k] =
      {x : V → ℝ | x v ≤ k*d}.indicator (1 : (V → ℝ) → ℝ) := by
  induction k with
  | zero =>
    ext x
    simp [zeroTest,Set.indicator]
  | succ k ih =>
    ext x
    change zeroTest v ((dates d)^[k+1] x) = _
    rw [Function.iterate_succ_apply]
    change (zeroTest v ∘ (dates d)^[k]) (dates d x) = _
    rw [ih]
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, dates, clip, Nat.cast_succ]
    have : 0 ≤ (k:ℝ)*d := by positivity
    simp only [max_le_iff,this,true_and]
    split_ifs <;> first | rfl | linarith

theorem valid_probability {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P] :
    Valid (fun f => ∫ a, f a ∂P) := by
  intro f hf
  refine ⟨integral_nonneg (fun a => (hf a).1), ?_⟩
  by_cases hi : Integrable f P
  · simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun x => (hf x).2)
  · simp [integral_undef hi]

theorem calibrator (hd : 0 < d) (h : ErrorRate ρ) (v : V)
    (P : Measure (V → ℝ)) [IsProbabilityMeasure P] (hp : P {x | x v ≤ 0} = 0) :
    let ν := observed ρ (dates d) (fun f => ∫ x, f x ∂P)
    0 < ν (zeroTest v) ∧ 0 < ν (zeroTest v ∘ dates d) ∧
      ν (zeroTest v) / ν (zeroTest v ∘ dates d) = ρ := by
  let μ : ((V → ℝ) → ℝ) → ℝ := fun f => ∫ x, f x ∂P
  have hf : InRange (zeroTest v) := by
    intro x
    unfold zeroTest
    split <;> simp
  have hu (k : ℕ) : μ (zeroTest v ∘ (dates d)^[k]) = P.real {x | x v ≤ k*d} := by
    rw [test_shift hd]
    exact integral_indicator_one (measurableSet_le (measurable_pi_apply _) measurable_const)
  have hz : μ (zeroTest v) = 0 := by simpa [measureReal_def,hp] using hu 0
  have hv : ∃ k : ℕ, 0 < μ (zeroTest v ∘ (dates d)^[k]) := by
    by_contra! hn
    have hzero : ∀ k : ℕ, P {x | x v ≤ k*d} = 0 := by
      intro k
      specialize hn k
      rw [hu k] at hn
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hn measureReal_nonneg)
    have huniv : (⋃ k : ℕ, {x : V → ℝ | x v ≤ k*d}) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨k,hk⟩ := exists_nat_ge (x v / d)
      exact Set.mem_iUnion.mpr ⟨k,(div_le_iff₀ hd).mp hk⟩
    have := measure_iUnion_null hzero
    rw [huniv,measure_univ] at this
    exact one_ne_zero this
  exact ⟨(observed_positive h (valid_probability P) hf _).mpr hv,
    learn_rate h (valid_probability P) hf hz hv⟩

end CalibratedDates
