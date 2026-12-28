module
public import Parsimony.Perfect
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

open Filter Topology

variable {p : ℝ}

theorem necessary (hp : 0 < p) (hp' : p < 1/2)
    (all : ∀ n, 0 ≤ meanGap (witness p n)) : Region p := by
  let h := 1-2*p
  have h₀ : 0 < h := by unfold h; linarith
  have h₁ : h < 1 := by unfold h; linarith
  have g (n : ℕ) : 0 ≤ 2*sn p n*dn p n - (dn p n)^2 - (h*sn p n)^2 := by
    have hn := all n
    rw [witness_gap hp hp' n] at hn
    exact nonneg_of_mul_nonneg_right hn (by linarith)
  have lower (n : ℕ) : h^2/4 ≤ dn p n := by
    have u := (s_bounds hp hp' n).1
    have k : h^2 * (1/2) ≤ h^2 * sn p n := by gcongr
    apply le_of_mul_le_mul_right _ (show 0 < sn p n by linarith)
    nlinarith [g n,sq_nonneg (dn p n),mul_le_mul_of_nonneg_right k (show 0 ≤ sn p n by linarith)]
  let D := ⨅ n, dn p n
  have td : Tendsto (dn p) atTop (𝓝 D) := tendsto_atTop_ciInf (decreasing hp hp')
    ⟨h^2/4,by rintro _ ⟨n,rfl⟩; exact lower n⟩
  have hd : 0 < D := lt_of_lt_of_le (by positivity) (ge_of_tendsto' td lower)
  let S := 2-D/(h*D)
  have ts : Tendsto (sn p) atTop (𝓝 S) := by
    have tm : Tendsto (fun n => dn p (n+1)) atTop (𝓝 D) :=
      (tendsto_add_atTop_iff_nat 1).mpr td
    have e : sn p = fun n => 2-dn p (n+1)/(h*dn p n) := by
      funext n
      rw [stepD]
      have d := (d_bounds hp hp' n).1
      change _ = 2-h*(2-sn p n)*dn p n/(h*dn p n)
      field_simp
      ring
    rw [e]
    exact tendsto_const_nhds.sub (tm.div (td.const_mul h) (by positivity))
  have hs : 0 < S := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (ge_of_tendsto' ts fun n => (s_bounds hp hp' n).1)
  have eq : h*(2-S) = 1 := by unfold S; field_simp; ring
  have eq' : S = 2*S-3*S^2/2+D^2/2 := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr ts)
    simp only [stepS]
    exact ((ts.const_mul 2).sub (((ts.pow 2).const_mul 3).div_const 2)).add
      ((td.pow 2).div_const 2)
  have sign : 0 ≤ 2*S*D-D^2-(h*S)^2 := ge_of_tendsto'
    ((((ts.const_mul 2).mul td).sub (td.pow 2)).sub ((ts.const_mul h).pow 2)) g
  have u : S < 1 := by nlinarith
  have lt : D < S := by nlinarith [mul_pos hs (sub_pos.mpr u)]
  refine ⟨D/S,div_pos hd hs,(div_lt_one hs).mpr lt,?_,?_⟩
  · change h*(4-2*(D/S)^2) = 3-(D/S)^2
    field_simp
    linear_combination (4*h-2) * eq' + 2*S * eq
  · change h^2 ≤ 2*(D/S) - (D/S)^2
    field_simp
    linarith

/-- Exact topology-independent criterion, including strict improvement outside it. -/
theorem sharp (p : ℝ) (hp : 0 < p) (hp' : p < 1/2) :
    (Region p ∧ ∀ v, bounded v p p → 0 < meanGap v) ∨
    (¬ Region p ∧ ∃ n, meanGap (witness p n) < 0) := by
  by_cases h : Region p
  · exact Or.inl ⟨h,region_positive h⟩
  · refine Or.inr ⟨h,?_⟩
    by_contra! bad
    exact h (necessary hp hp' bad)

end Parsimony
