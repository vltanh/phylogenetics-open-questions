import BalancedOLS.Defs

open scoped BigOperators
namespace BalancedOLS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compact-ball argument in Theorem 1. -/
theorem exists_minimizer [ProperSpace E] (C : Set E) (d : E)
    (hc : IsClosed C) (hz : (0 : E) ∈ C) :
    ∃ x, Minimizer C d x := by
  let K := C ∩ Metric.closedBall d (dist (0 : E) d)
  have hk : IsCompact K :=
    (isCompact_closedBall d (dist (0 : E) d)).of_isClosed_subset
      (hc.inter Metric.isClosed_closedBall) (fun _ h => h.2)
  have h0 : (0 : E) ∈ K := ⟨hz, Metric.mem_closedBall.mpr le_rfl⟩
  have hcont : Continuous (fun y : E => dist y d) := continuous_id.dist continuous_const
  obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨x, hx.1, ?_⟩
  intro y hy
  have hdist : dist x d ≤ dist y d := by
    by_cases hyb : y ∈ Metric.closedBall d (dist (0 : E) d)
    · exact hm ⟨hy, hyb⟩
    · exact le_trans (Metric.mem_closedBall.mp hx.2)
        (le_of_lt (lt_of_not_ge (fun h => hyb (Metric.mem_closedBall.mpr h))))
  have hn : ‖d - x‖ ≤ ‖d - y‖ := by
    simpa only [dist_comm x d, dist_comm y d, dist_eq_norm] using hdist
  unfold loss
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- One-sided first-order condition, with the explicit step from the paper. -/
theorem direction_nonpositive {C : Set E} {d x v : E}
    (hm : Minimizer C d x) (hv : FeasibleDir C x v) :
    inner ℝ (d - x) v ≤ 0 := by
  obtain ⟨ε, hε, hfeas⟩ := hv
  by_contra! hb
  let a : ℝ := ‖v‖ ^ 2
  let b : ℝ := inner ℝ (d - x) v
  have ha : 0 ≤ a := sq_nonneg _
  have hb' : 0 < b := hb
  have hden : 0 < a + 1 := by linarith
  let t : ℝ := min ε (b / (a + 1))
  have ht : 0 < t := lt_min hε (div_pos hb' hden)
  have hte : t ≤ ε := min_le_left _ _
  have htb : t * (a + 1) ≤ b :=
    (le_div_iff₀ hden).mp (min_le_right ε (b / (a + 1)))
  have hsmall : t * a < b := by nlinarith only [ht, htb]
  have hneg : t * (t * a - 2 * b) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith)
  have hcost := hm.2 _ (hfeas t ht.le hte)
  unfold loss at hcost
  rw [show d - (x + t • v) = (d - x) - t • v by abel,
      norm_sub_sq_real (d - x) (t • v), real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.le] at hcost
  change t * (t * ‖v‖ ^ 2 - 2 * inner ℝ (d - x) v) < 0 at hneg
  nlinarith only [hcost, hneg]

/-- The balanced directions all have zero residual score. -/
theorem balanced_orthogonal {ι : Type*} {C : Set E} {d x : E}
    (v : ι → E) (I J : Finset ι)
    (hm : Minimizer C d x) (hbal : Balanced C x v I J) :
    ∀ j ∈ J, inner ℝ (d - x) (v j) = 0 := by
  classical
  have hold : ∀ i ∈ I, inner ℝ (d - x) (v i) = 0 := by
    intro i hi
    have hp := direction_nonpositive hm (hbal.1 i hi).1
    have hn := direction_nonpositive hm (hbal.1 i hi).2
    rw [inner_neg_right] at hn
    linarith
  intro j hj
  rcases hbal.2 j hj with hjI | ⟨S, hjS, hfeas, a, heq⟩
  · exact hold j hjI
  · have hsign : ∀ s ∈ S, inner ℝ (d - x) (v s) ≤ 0 :=
      fun s hs => direction_nonpositive hm (hfeas s hs)
    have hsum : (∑ s ∈ S, inner ℝ (d - x) (v s)) = 0 := by
      rw [← inner_sum, heq, inner_sum]
      exact Finset.sum_eq_zero (fun i hi => by
        rw [real_inner_smul_right, hold i hi, mul_zero])
    have hsumneg : (∑ s ∈ S, -inner ℝ (d - x) (v s)) = 0 := by
      rw [Finset.sum_neg_distrib, hsum, neg_zero]
    have hsingle : -inner ℝ (d - x) (v j) ≤
        ∑ s ∈ S, -inner ℝ (d - x) (v s) :=
      Finset.single_le_sum (fun s hs => neg_nonneg.mpr (hsign s hs)) hjS
    linarith [hsign j hjS, hsumneg]

/-- Theorem 1: every balanced refinement of an optimum is an OLS fit. -/
theorem refinement_ols {ι : Type*} {C : Set E} {d x : E}
    (v : ι → E) (I J : Finset ι) (w : ι → ℝ)
    (hm : Minimizer C d x) (hb : Balanced C x v I J)
    (hx : x = ∑ j ∈ J, w j • v j) :
    ∀ b : ι → ℝ, loss d x ≤ loss d (∑ j ∈ J, b j • v j) := by
  classical
  have hzero := balanced_orthogonal v I J hm hb
  have hsum : ∀ a : ι → ℝ, inner ℝ (d - x) (∑ j ∈ J, a j • v j) = 0 := by
    intro a
    rw [inner_sum]
    exact Finset.sum_eq_zero (fun j hj => by
      rw [real_inner_smul_right, hzero j hj, mul_zero])
  intro b
  let y : E := ∑ j ∈ J, b j • v j
  have hix : inner ℝ (d - x) x = 0 :=
    (congrArg (inner ℝ (d - x)) hx).trans (hsum w)
  have hiy : inner ℝ (d - x) y = 0 := hsum b
  have horth : inner ℝ (d - x) (y - x) = 0 := by
    rw [inner_sub_right, hiy, hix, sub_zero]
  change loss d x ≤ loss d y
  unfold loss
  rw [show d - y = (d - x) - (y - x) by abel, norm_sub_sq_real (d - x) (y - x), horth]
  nlinarith [sq_nonneg ‖y - x‖]

/-- Final assertion of Theorem 1: existence with prescribed nonnegative coefficients. -/
theorem exists_signed_refinement [ProperSpace E] {ι : Type*}
    (C : Set E) (d : E) (v : ι → E) (P : ι → Prop)
    (hc : IsClosed C) (hz : (0 : E) ∈ C)
    (hr : ∀ x ∈ C, ∃ (I J : Finset ι) (w : ι → ℝ),
      Balanced C x v I J ∧ x = (∑ j ∈ J, w j • v j) ∧
      (∀ j ∈ J, P j → 0 ≤ w j)) :
    ∃ (x : E) (J : Finset ι) (w : ι → ℝ), Minimizer C d x ∧
      x = (∑ j ∈ J, w j • v j) ∧ (∀ j ∈ J, P j → 0 ≤ w j) ∧
      (∀ b : ι → ℝ, loss d x ≤ loss d (∑ j ∈ J, b j • v j)) := by
  obtain ⟨x, hm⟩ := exists_minimizer C d hc hz
  obtain ⟨I, J, w, hb, hx, hs⟩ := hr x hm.1
  exact ⟨x, J, w, hm, hx, hs, refinement_ols v I J w hm hb hx⟩

/-- Lemma 4: scalar block normal equations and the pendant sign.
The averages and path identity are the inputs supplied by the tree argument. -/
theorem pendant_normal_equations
    (a b c DB DC DBC PB PC PBC w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a*b*(DB-PB) + a*c*(DC-PC) = 0)
    (h2 : a*b*(DB-PB) + b*c*(DBC-PBC) = 0)
    (h3 : a*c*(DC-PC) + b*c*(DBC-PBC) = 0)
    (hpath : PB + PC - PBC = 2*w) :
    2*w = DB + DC - DBC := by
  have hB : a*b*(DB-PB) = 0 := by linarith
  have hC : a*c*(DC-PC) = 0 := by linarith
  have hBC : b*c*(DBC-PBC) = 0 := by linarith
  have hB' : DB-PB = 0 :=
    (mul_eq_zero.mp hB).resolve_left (ne_of_gt (mul_pos ha hb))
  have hC' : DC-PC = 0 :=
    (mul_eq_zero.mp hC).resolve_left (ne_of_gt (mul_pos ha hc))
  have hBC' : DBC-PBC = 0 :=
    (mul_eq_zero.mp hBC).resolve_left (ne_of_gt (mul_pos hb hc))
  linarith

theorem pendant_nonnegative
    (a b c DB DC DBC PB PC PBC w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a*b*(DB-PB) + a*c*(DC-PC) = 0)
    (h2 : a*b*(DB-PB) + b*c*(DBC-PBC) = 0)
    (h3 : a*c*(DC-PC) + b*c*(DBC-PBC) = 0)
    (hpath : PB + PC - PBC = 2*w)
    (htriangle : 0 ≤ DB + DC - DBC) :
    0 ≤ w := by
  have h := pendant_normal_equations a b c DB DC DBC PB PC PBC w
    ha hb hc h1 h2 h3 hpath
  linarith

end BalancedOLS
