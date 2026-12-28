module
public import Growth.BaseCases
public import Growth.Limit
public import Growth.Deletions
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth

/-- Constant-factor growth order of the total number of shapes, answering Problem 5.2. -/
theorem growth_order :
    Asymptotics.IsTheta Filter.atTop extremal (fun n : ℕ => ((65 : ℝ) ^ (1/10 : ℝ))^n) := by
  change Asymptotics.IsTheta Filter.atTop extremal (fun n : ℕ => p^n)
  have bounds (n : ℕ) (hn : 10 ≤ n) :=
    finite_growth_bounds_of_upper (fun t ht =>
      count_of_valid (all_valid base_valid t ht firstRow first_mem)) n hn
  have nonneg (n : ℕ) (hn : 10 ≤ n) : 0 ≤ extremal n :=
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg p_pos.le 16)) (pow_nonneg p_pos.le n)).trans
      (bounds n hn).1
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (nonneg n hn), abs_of_nonneg p_pos.le]
      using (bounds n hn).2
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨p^16, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with n hn
    have lo := (bounds n hn).1
    rw [← div_eq_inv_mul] at lo
    simpa [Real.norm_eq_abs, abs_of_nonneg (nonneg n hn), abs_of_nonneg p_pos.le,
      mul_comm] using (div_le_iff₀ (pow_pos p_pos 16)).mp lo

/-- The exponential base for the maximum number of unlabelled nonempty
leaf-induced shapes in a single binary phylogeny. -/
theorem exact_growth :
    Filter.Tendsto (fun n : ℕ => (extremal n) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds ((65 : ℝ) ^ (1/10:ℝ))) := by
  apply growth_of_bound
  intro t ht
  exact count_of_valid (all_valid base_valid t ht firstRow first_mem)

/-- Finite bounds for omitting d leaves. The upper bound holds for every host
and one host at each n attains the lower bounds simultaneously for all d. -/
theorem sparse_deletion_bounds (n : ℕ) (hn : 3 ≤ n) :
    (∀ t : Tree, leaves t = n → ∀ d < n,
      (SampleSize.layer t (n-d)).card ≤ (((2*n-1)/3+d-1).choose d)) ∧
    ∃ t : Tree, leaves t = n ∧ ∀ d < n,
      2^d * ((n-3)/3).choose d ≤ (SampleSize.layer t (n-d)).card := by
  constructor
  · rintro t rfl d hd
    exact Deletions.deletion_upper t d (by omega) hd.le
  · obtain ⟨t,ht,h⟩ := Deletions.deletion_lower n hn
    exact ⟨t,ht,fun d _ => h d⟩

end LeafGrowth
