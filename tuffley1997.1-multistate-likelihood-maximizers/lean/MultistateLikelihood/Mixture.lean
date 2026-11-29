module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Independent Bernoulli mixtures and all maximizers

The support of an independent Bernoulli distribution on edge subsets is the
interval between its forced and possible edges. A bounded mixture attains its
bound exactly when every supported coefficient does. For an interval-convex
family of maximizing coefficients, checking the two endpoints suffices.
-/

namespace MultistateLikelihood

open scoped BigOperators

variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def bernoulliWeight (q : E → ℝ) (D : Finset E) : ℝ :=
  (∏ e ∈ D, q e) * ∏ e ∈ Dᶜ, (1 - q e)

noncomputable def mixture (q : E → ℝ) (f : Finset E → ℝ) : ℝ :=
  ∑ D : Finset E, bernoulliWeight q D * f D

noncomputable def forced (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => q e = 1)

noncomputable def possible (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => 0 < q e)

@[simp] theorem mem_forced {q : E → ℝ} {e : E} : e ∈ forced q ↔ q e = 1 := by
  simp [forced]

@[simp] theorem mem_possible {q : E → ℝ} {e : E} : e ∈ possible q ↔ 0 < q e := by
  simp [possible]

theorem forced_subset_possible (q : E → ℝ) : forced q ⊆ possible q := by
  intro e he
  simp only [mem_forced] at he
  simp [he]

theorem weight_nonneg (q : E → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (D : Finset E) : 0 ≤ bernoulliWeight q D := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun e _ => (hq e).1)
  · exact Finset.prod_nonneg (fun e _ => sub_nonneg.mpr (hq e).2)

theorem sum_weight (q : E → ℝ) : ∑ D : Finset E, bernoulliWeight q D = 1 := by
  simpa [bernoulliWeight] using (Fintype.prod_add q (fun e => 1 - q e)).symm

theorem weight_pos_iff (q : E → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (D : Finset E) : 0 < bernoulliWeight q D ↔ forced q ⊆ D ∧ D ⊆ possible q := by
  have hn : bernoulliWeight q D ≠ 0 ↔ forced q ⊆ D ∧ D ⊆ possible q := by
    rw [bernoulliWeight, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.prod_ne_zero_iff]
    constructor
    · rintro ⟨hcut, hkeep⟩
      constructor
      · intro e he
        by_contra heD
        exact hkeep e (Finset.mem_compl.mpr heD) (by simp [mem_forced.mp he])
      · intro e he
        exact mem_possible.mpr (lt_of_le_of_ne (hq e).1 (Ne.symm (hcut e he)))
    · rintro ⟨hforced, hpossible⟩
      constructor
      · intro e he
        exact ne_of_gt (mem_possible.mp (hpossible he))
      · intro e he hzero
        have heq : q e = 1 := by linarith
        exact Finset.mem_compl.mp he (hforced (mem_forced.mpr heq))
  exact (lt_iff_le_and_ne).trans ⟨fun h => hn.mp h.2.symm,
    fun h => ⟨weight_nonneg q hq D, (hn.mpr h).symm⟩⟩

theorem mixture_le (q : E → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (f : Finset E → ℝ) (c : ℝ) (hf : ∀ D, f D ≤ c) : mixture q f ≤ c := by
  calc
    mixture q f ≤ ∑ D : Finset E, bernoulliWeight q D * c := by
      exact Finset.sum_le_sum (fun D _ => mul_le_mul_of_nonneg_left (hf D) (weight_nonneg q hq D))
    _ = c := by rw [← Finset.sum_mul, sum_weight, one_mul]

theorem mixture_eq_iff_supported (q : E → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (f : Finset E → ℝ) (c : ℝ) (hf : ∀ D, f D ≤ c) :
    mixture q f = c ↔ ∀ D, forced q ⊆ D → D ⊆ possible q → f D = c := by
  constructor
  · intro hmix
    have hzero : ∑ D : Finset E, bernoulliWeight q D * (c - f D) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight, one_mul]
      exact sub_eq_zero.mpr hmix.symm
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun D _ => mul_nonneg (weight_nonneg q hq D) (sub_nonneg.mpr (hf D)))).mp hzero
    intro D hD1 hD2
    have hw : bernoulliWeight q D ≠ 0 := ne_of_gt ((weight_pos_iff q hq D).mpr ⟨hD1, hD2⟩)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (hall D (Finset.mem_univ D))).resolve_left hw)).symm
  · intro hall
    calc
      mixture q f = ∑ D : Finset E, bernoulliWeight q D * c := by
        apply Finset.sum_congr rfl
        intro D _
        by_cases hw : bernoulliWeight q D = 0
        · simp [hw]
        · have hpos : 0 < bernoulliWeight q D :=
            lt_of_le_of_ne (weight_nonneg q hq D) (Ne.symm hw)
          obtain ⟨hD1, hD2⟩ := (weight_pos_iff q hq D).mp hpos
          rw [hall D hD1 hD2]
      _ = c := by rw [← Finset.sum_mul, sum_weight, one_mul]

/-- Only two evaluations are needed when maximizing coefficients are closed
under taking intermediate subsets. -/
theorem mixture_eq_iff_extremes (q : E → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (f : Finset E → ℝ) (c : ℝ) (hf : ∀ D, f D ≤ c)
    (hinterval : ∀ A B C : Finset E, A ⊆ B → B ⊆ C → f A = c → f C = c → f B = c) :
    mixture q f = c ↔ f (forced q) = c ∧ f (possible q) = c := by
  rw [mixture_eq_iff_supported q hq f c hf]
  constructor
  · intro h
    exact ⟨h _ (Finset.Subset.refl _) (forced_subset_possible q),
      h _ (forced_subset_possible q) (Finset.Subset.refl _)⟩
  · rintro ⟨hA, hC⟩ B hAB hBC
    exact hinterval _ _ _ hAB hBC hA hC

end MultistateLikelihood
