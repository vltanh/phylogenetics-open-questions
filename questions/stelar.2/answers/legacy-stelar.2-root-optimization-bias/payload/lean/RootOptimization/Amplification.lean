import RootOptimization.Quartet

set_option autoImplicit false

namespace RootOptimization

/-! Exact weighted-quartet and contamination algebra.  These statements do not
assert that an arbitrary larger gene tree has the weighted quartet score: that
tree-substitution bridge is a separate, explicitly recorded open proof task. -/

theorem expected_weighted_gap (p : Fin 3 → ℝ)
    (hsum : ∑ g : Fin 3, p g = 1) (a : ℕ) (ha : 1 ≤ a) :
    (∑ g : Fin 3, p g * (weightedBest a 1 g : ℝ)) -
      (∑ g : Fin 3, p g * (weightedBest a 0 g : ℝ)) =
        2 * (a : ℝ) * (1 - p 0) := by
  norm_num [Fin.sum_univ_succ, weighted_pendant a ha,
    weighted_balanced a ha] at hsum ⊢
  have hmul := congrArg (fun z : ℝ => 2 * (a : ℝ) * z) hsum
  nlinarith [hmul]

theorem weighted_msc_gap (p : Fin 3 → ℝ)
    (hsum : ∑ g : Fin 3, p g = 1) (a : ℕ) (ha : 1 ≤ a)
    (x y : ℝ) (hzero : p 0 = 1 - (2 / 3) * x * y) :
    (∑ g : Fin 3, p g * (weightedBest a 1 g : ℝ)) -
      (∑ g : Fin 3, p g * (weightedBest a 0 g : ℝ)) =
        (4 / 3) * (a : ℝ) * x * y := by
  rw [expected_weighted_gap p hsum a ha, hzero]
  ring

/-- A finite mixture estimate; `bad` is the mean score difference on the
exceptional part, not an assertion about a tree algorithm. -/
theorem mixture_advantage {a M eps bad : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (heps : 0 ≤ eps)
    (hsmall : eps ≤ a / (2 * (3 * M + a))) (hbad : -M ≤ bad) :
    a / 6 ≤ (1 - eps) * (a / 3) + eps * bad := by
  have hden : 0 < 2 * (3 * M + a) := by positivity
  have hbudget : eps * (2 * (3 * M + a)) ≤ a :=
    (le_div_iff₀ hden).1 hsmall
  have herror : 0 ≤ eps * (bad + M) :=
    mul_nonneg heps (by linarith)
  nlinarith

/-- The explicit cubic capacity permits the convenient error budget
(a-1)/(6 M).  Its interpretation as a clonal-tree construction is not assumed. -/
theorem capacity_amplification {a M eps bad : ℝ}
    (ha : 1 ≤ a) (hcapacity : M = (a + 3) * (a + 2) * (a + 1) / 6)
    (heps : 0 ≤ eps) (hsmall : eps ≤ (a - 1) / (6 * M))
    (hbad : -M ≤ bad) :
    a / 6 ≤ (1 - eps) * (a / 3) + eps * bad := by
  have ha0 : 0 ≤ a := by linarith
  have hM : 0 < M := by rw [hcapacity]; positivity
  have hcap : a * (a - 1) ≤ 3 * M := by
    rw [hcapacity]
    nlinarith [sq_nonneg a, pow_nonneg ha0 3]
  have hcompare : (a - 1) / (6 * M) ≤ a / (2 * (3 * M + a)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  exact mixture_advantage (by linarith) (le_of_lt hM) heps
    (hsmall.trans hcompare) hbad

end RootOptimization
