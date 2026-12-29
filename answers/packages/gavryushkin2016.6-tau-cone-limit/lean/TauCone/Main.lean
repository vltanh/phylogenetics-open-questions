import TauCone.Expectation
import TauCone.RootCut
import TauCone.Survival
import TauCone.Cube

set_option autoImplicit false

open Filter

namespace TauCone

theorem finite_bound_rate {n r : ℕ} (hr : 2 ≤ r) (hn : r^2+2 ≤ n) :
    finiteBound n r ≤ 12/(r:ℝ) := by
  have hrR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (r:ℝ)^2+2 ≤ n := by exact_mod_cast hn
  have hN : (1:ℝ) < n := by nlinarith
  have hr0 : (0:ℝ) < r := by linarith
  have hN1 : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hN2 : (0:ℝ) < (n:ℝ)-2 := by nlinarith
  have hR1 : (0:ℝ) < (r:ℝ)+1 := by positivity
  have hR2 : (0:ℝ) < (r:ℝ)+2 := by positivity
  have ha : 2*cherryBound n r ≤ 4/(r:ℝ) := by
    have ratio : ((n:ℝ)-(r:ℝ))/((n:ℝ)-1) ≤ 1 :=
      (div_le_one hN1).mpr (by linarith)
    calc
      _ = (4/((r:ℝ)+1))*(((n:ℝ)-(r:ℝ))/((n:ℝ)-1)) := by
        unfold cherryBound
        field_simp [ne_of_gt hN1, ne_of_gt hR1] <;> ring
      _ ≤ 4/((r:ℝ)+1) := by
        have hh := mul_le_mul_of_nonneg_left ratio
          (by positivity : 0 ≤ 4/((r:ℝ)+1))
        simpa using hh
      _ ≤ 4/(r:ℝ) := div_le_div_of_nonneg_left (by norm_num) hr0 (by linarith)
  have hb : 2*cutBound n r ≤ 4/(r:ℝ) := by
    have ratio : ((n:ℝ)-(r:ℝ)-1)/((n:ℝ)-1) ≤ 1 :=
      (div_le_one hN1).mpr (by linarith)
    calc
      _ = (4/((r:ℝ)+2))*(((n:ℝ)-(r:ℝ)-1)/((n:ℝ)-1)) := by
        unfold cutBound
        field_simp [ne_of_gt hN1, ne_of_gt hR2] <;> ring
      _ ≤ 4/((r:ℝ)+2) := by
        have hh := mul_le_mul_of_nonneg_left ratio
          (by positivity : 0 ≤ 4/((r:ℝ)+2))
        simpa using hh
      _ ≤ 4/(r:ℝ) := div_le_div_of_nonneg_left (by norm_num) hr0 (by linarith)
  have hc : (4*(r:ℝ)-6)/((n:ℝ)-2) ≤ 4/(r:ℝ) := by
    apply (div_le_div_iff₀ hN2 hr0).mpr
    nlinarith
  unfold finiteBound
  exact (add_le_add (add_le_add ha hb) hc).trans_eq (by ring)

theorem rate_choice_valid {n r : ℕ} (hr : 2 ≤ r) (hn : r^2+2 ≤ n) :
    2*r ≤ n := by
  have h : r*2 ≤ r*r := Nat.mul_le_mul_left r hr
  nlinarith

/-- Quantitative modulus derived from the finite probability inequality. -/
theorem cone_probability_modulus {μ : ℕ → ℝ}
    (hfinite : ∀ n k, 2 ≤ k → 2*k ≤ n → 1-μ n ≤ finiteBound n k)
    {n r : ℕ} (hr : 2 ≤ r) (hn : r^2+2 ≤ n) :
    1-μ n ≤ 12/(r:ℝ) := by
  exact (hfinite n r hr (rate_choice_valid hr hn)).trans (finite_bound_rate hr hn)

theorem cone_probability_tendsto_one {μ : ℕ → ℝ}
    (hprob : ∀ n, μ n ≤ 1)
    (hfinite : ∀ n k, 2 ≤ k → 2*k ≤ n → 1-μ n ≤ finiteBound n k) :
    Tendsto μ atTop (nhds 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (max (2:ℝ) (12/ε))
  have hr2 : 2 ≤ r := by
    have h2 : (2:ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
    exact_mod_cast h2.le
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hratio : 12/(r:ℝ) < ε := by
    apply (div_lt_iff₀ hr0).mpr
    have hdiv : 12/ε < (r:ℝ) := lt_of_le_of_lt (le_max_right _ _) hr
    have hh := (div_lt_iff₀ hε).mp hdiv
    nlinarith
  refine ⟨r^2+2, ?_⟩
  intro n hn
  have hm := cone_probability_modulus hfinite hr2 hn
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hprob n))]
  linarith

end TauCone
