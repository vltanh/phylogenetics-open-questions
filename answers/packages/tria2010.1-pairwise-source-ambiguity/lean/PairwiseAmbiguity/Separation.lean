module

public import PairwiseAmbiguity.CountDefs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical
open Filter Real

variable {I J : Type} [Fintype I]

private theorem exponential_bound (p g : I → ℝ) (hp : law p)
    (h : ∑ i, p i * g i < 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m : ℕ, ∀ u : (Fin m → I) → ℝ,
      (∀ x, u x ≤ 1) → (∀ x, 0 < u x → 0 ≤ ∑ t, g (x t)) →
        (∑ x, productMass p x * u x) ≤ r^m := by
  let F (s : ℝ) := ∑ i, p i * exp (s * g i)
  have he : F 0 = 1 := by simp [F,hp.2]
  have hd : HasDerivAt F (∑ i, p i * g i) 0 := by
    apply HasDerivAt.fun_sum (A := fun i s => p i * exp (s * g i))
    intro i _
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (g i)).exp.const_mul (p i))
  have hs := hd.tendsto_slope_zero_right.eventually_lt_const h
  have hpos : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs',hs⟩ := (hpos.and hs).exists
  simp only [zero_add,smul_eq_mul,he] at hs
  have hsmall : F s < 1 := by
    by_contra! h'
    exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hs'.le) (sub_nonneg.mpr h'))) hs
  have hne : (univ : Finset I).Nonempty := by
    by_contra! h'
    have := hp.2
    simp [h'] at this
  have hr : 0 < F s := sum_pos (fun i _ => mul_pos (hp.1 i) (exp_pos _)) hne
  refine ⟨F s,hr,hsmall,fun m u hu hevent => ?_⟩
  calc
    _ ≤ ∑ x : Fin m → I, ∏ t, (p (x t) * exp (s * g (x t))) := by
      refine sum_le_sum fun x _ => ?_
      rw [prod_mul_distrib,← exp_sum,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => (hp.1 (x i)).le))
      rcases le_or_gt (u x) 0 with hx|hx
      · exact hx.trans (exp_nonneg _)
      exact (hu x).trans (one_le_exp (mul_nonneg hs'.le (hevent x hx)))
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin m => I) (fun _ i => p i * exp (s * g i))]
      simp [F]

/-- `thm:separate` A differing feature mean admits a deterministic test with exponentially small risk. -/
theorem unequal_mean_test (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (j : J) (h : featureMean f p j < featureMean f q j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m : ℕ, ∃ t : (J → ℕ) → ℝ,
      (∀ z, t z = 0 ∨ t z = 1) ∧ risk f p q m t ≤ 2 * ρ^m := by
  obtain ⟨a,ha,hb⟩ := exists_between h
  have low : ∑ i, p i * ((f i j : ℝ) - a) < 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]
    exact sub_neg.mpr ha
  have high : ∑ i, q i * (a - (f i j : ℝ)) < 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hq.2,one_mul]
    exact sub_neg.mpr hb
  obtain ⟨r,hr,hr',hrm⟩ := exponential_bound p _ hp low
  obtain ⟨s,hs,hs',hsm⟩ := exponential_bound q _ hq high
  refine ⟨max r s,lt_max_of_lt_left hr,max_lt hr' hs',fun m => ?_⟩
  let t (z : J → ℕ) : ℝ := if m * a ≤ (z j : ℝ) then 1 else 0
  refine ⟨t, fun z => by unfold t; split <;> simp, ?_⟩
  unfold risk
  rw [sum_add_distrib,two_mul]
  refine add_le_add ((hrm m _ ?_ ?_).trans (pow_le_pow_left₀ hr.le (le_max_left _ _) _))
    ((hsm m _ ?_ ?_).trans (pow_le_pow_left₀ hs.le (le_max_right _ _) _))
  · intro x
    unfold t
    split <;> norm_num
  · intro x hx
    unfold t observable at hx
    split at hx
    · rename_i h'
      simpa [sum_sub_distrib,sub_nonneg] using h'
    · norm_num at hx
  · intro x
    unfold t
    split <;> norm_num
  · intro x hx
    unfold t observable at hx
    split at hx
    · norm_num at hx
    · rename_i h'
      simpa [sum_sub_distrib,sub_nonneg] using (le_of_not_ge h')

end PairwiseAmbiguity
