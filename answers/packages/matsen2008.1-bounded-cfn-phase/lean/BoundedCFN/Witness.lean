import BoundedCFN.Bounds

namespace BoundedCFN
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem endpoint_admissible {a b lo c : ℝ} (hband : Band a b lo c) (i : Fin 16) :
    Admissible a b lo c (endpoint a b c i) := by
  rcases hband with ⟨ha,hab,hb,hlo,hlc,hc⟩
  fin_cases i <;> constructor <;>
    norm_num [endpoint, midpoint, halfwidth, sig1, sig2, sig3, sig4] <;> linarith

theorem weights_lower {r : ℝ} (hr : r ≤ 1) (i : Fin 16) : r/16 ≤ weights r i := by
  by_cases h : balanced i
  · simp [weights,h]
    linarith
  · simp [weights,h]

theorem weights_nonnegative {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (i : Fin 16) :
    0 ≤ weights r i :=
  le_trans (by positivity) (weights_lower hr1 i)

theorem weights_total (r : ℝ) : (∑ i : Fin 16, weights r i) = 1 := by
  norm_num [weights, balanced, Fin.sum_univ_succ]
  ring

theorem share_identity {a b : ℝ} (c : ℝ) (hab : a < b) :
    uniformShare a b c * (b-a)^2 = c*(a+b)^2-4*a*b := by
  have hd : (b-a)^2 ≠ 0 := pow_ne_zero _ (ne_of_gt (sub_pos.mpr hab))
  exact div_mul_cancel₀ _ hd

theorem share_bounds {a b lo c : ℝ} (hband : Band a b lo c)
    (hth : 4*a*b ≤ c*(a+b)^2) : 0 ≤ uniformShare a b c ∧ uniformShare a b c < 1 := by
  rcases hband with ⟨ha,hab,hb,hlo,hlc,hc⟩
  have hd : 0 < (b-a)^2 := sq_pos_of_pos (sub_pos.mpr hab)
  have hk : 0 < (a+b)^2 := by have hb0 := lt_trans ha hab; positivity
  constructor
  · exact div_nonneg (sub_nonneg.mpr hth) hd.le
  · apply (div_lt_one hd).2
    nlinarith [mul_pos (sub_pos.mpr hc) hk]

theorem share_positive {a b c : ℝ} (hab : a < b)
    (hth : 4*a*b < c*(a+b)^2) : 0 < uniformShare a b c :=
  div_pos (sub_pos.mpr hth) (sq_pos_of_pos (sub_pos.mpr hab))

theorem witness_formula (a b c r : ℝ)
    (hrel : r*(b-a)^2 = c*(a+b)^2-4*a*b) (T : Fin 3) (j : Fin 8) :
    (∑ i : Fin 16, weights r i * fourier T (endpoint a b c i) j) =
      commonPoint a b c r j := by
  fin_cases T <;> fin_cases j <;>
    norm_num [weights, balanced, fourier, relabel, base, endpoint,
      midpoint, halfwidth, sig1, sig2, sig3, sig4, commonPoint, Fin.sum_univ_succ]
  all_goals first | ring1 | nlinarith [hrel]

theorem common_witness {a b lo c r : ℝ} (hband : Band a b lo c)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrel : r*(b-a)^2 = c*(a+b)^2-4*a*b) :
    common a b lo c (commonPoint a b c r) := by
  intro T
  refine ⟨16, weights r, endpoint a b c, weights_nonnegative hr0 hr1,
    weights_total r, endpoint_admissible hband, ?_⟩
  intro j
  exact (witness_formula a b c r hrel T j).symm

theorem common_threshold_iff {a b lo c : ℝ} (hband : Band a b lo c) :
    (∃ q : Moments, common a b lo c q) ↔ 4*a*b ≤ c*(a+b)^2 := by
  constructor
  · rintro ⟨q,hq⟩
    exact common_threshold_necessary hband hq
  · intro hth
    have hr := share_bounds hband hth
    exact ⟨commonPoint a b c (uniformShare a b c),
      common_witness hband hr.1 hr.2.le (share_identity c hband.2.1)⟩

theorem boundary_witness {a b lo c : ℝ} (hband : Band a b lo c)
    (heq : c*(a+b)^2 = 4*a*b) : common a b lo c (boundaryPoint a b) := by
  have hrel : (0:ℝ)*(b-a)^2 = c*(a+b)^2-4*a*b := by linarith
  have h := common_witness hband (show (0:ℝ) ≤ 0 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num) hrel
  have he : commonPoint a b c 0 = boundaryPoint a b := by
    funext j
    fin_cases j <;> norm_num [commonPoint, boundaryPoint, midpoint]
    all_goals nlinarith [heq]
  rwa [he] at h

end BoundedCFN
