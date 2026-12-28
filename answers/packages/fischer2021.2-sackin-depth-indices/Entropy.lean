import DepthIndices

namespace DepthIndices

private theorem power_sum_pos {z : ℝ} (p : 0<z) (t : Tree) (d : ℕ) :
    0 < score (fun i => z^i) t d := by
  induction t generalizing d with
  | leaf => exact pow_pos p _
  | fork l r il ir => exact add_pos (il _) (ir _)

private theorem score_neg (f : ℕ → ℝ) (t : Tree) (d : ℕ) :
    score (fun i => -f i) t d = -(score f t d) := by
  induction t generalizing d with
  | leaf => rfl
  | fork l r il ir => simp [score,il,ir]; ring

/-- Rényi entropy in natural-log units of the literal fair-split leaf masses. -/
noncomputable def renyi (a : ℝ) (t : Tree) : ℝ :=
  Real.log (score (fun d => (((1/2:ℝ)^d)^a)) t 0) / (1-a)

theorem renyi_power_sum (a : ℝ) (t : Tree) :
    renyi a t = Real.log (score (fun d => (((1/2:ℝ)^a)^d)) t 0) / (1-a) := by
  unfold renyi
  simp_rw [Real.rpow_pow_comm (by norm_num : (0:ℝ)≤1/2) a]

/-- Global extrema, over all trees of the same size, for all positive finite orders except one. -/
theorem renyi_maximizers {a : ℝ} (ha : 0<a) (hn : a≠1)
    {k : ℕ} (hk : 1≤k) (t : Tree) (lo : 2^k≤leaves t) (hi : leaves t≤2^(k+1)) :
    (∀ u, leaves u = leaves t → renyi a u ≤ renyi a t) ↔ band t k := by
  let z : ℝ := (1/2:ℝ)^a
  have half : (0:ℝ)<1/2 := by norm_num
  have half1 : (1/2:ℝ)<1 := by norm_num
  have zp : 0<z := Real.rpow_pos_of_pos half _
  have z1 : z<1 := Real.rpow_lt_one half.le half1 ha
  by_cases h : a<1
  · have zh : (1/2:ℝ)<z := by
      simpa [z] using Real.rpow_lt_rpow_of_exponent_gt half half1 h
    have sign : (2*z-1)*(z-1)<0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [← neg_geometric_minimizers zp sign hk t lo hi]
    unfold IsMinimum
    apply forall_congr'
    intro u
    apply imp_congr_right
    intro _
    rw [renyi_power_sum,renyi_power_sum,div_le_div_iff_of_pos_right (by linarith : 0<1-a),
      Real.log_le_log_iff (power_sum_pos zp u 0) (power_sum_pos zp t 0),
      score_neg,score_neg,neg_le_neg_iff]
  · have ag : 1<a := by rcases lt_or_gt_of_ne hn with alt|alt <;> first | exact alt | contradiction
    have zh : z<(1/2:ℝ) := by
      simpa [z] using Real.rpow_lt_rpow_of_exponent_gt half half1 ag
    have sign : 0<(2*z-1)*(z-1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [← geometric_minimizers zp sign hk t lo hi]
    unfold IsMinimum
    apply forall_congr'
    intro u
    apply imp_congr_right
    intro _
    rw [renyi_power_sum,renyi_power_sum,div_le_div_right_of_neg (by linarith : 1-a<0),
      Real.log_le_log_iff (power_sum_pos zp t 0) (power_sum_pos zp u 0)]

end DepthIndices
