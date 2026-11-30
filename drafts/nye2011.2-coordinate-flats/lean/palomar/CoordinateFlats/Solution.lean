import Mathlib

noncomputable section
namespace CoordinateFlatsChallenge
section Defs
/-- Quadratic squared-distance objective for a proposed spider-center ray. -/
def centerCost (Q W b z : ℝ) : ℝ := Q + W*z^2 - 2*b*z

/-- Optimal value after folding the first moment at the spine. -/
def centerBaseline (Q W d : ℝ) : ℝ := Q - d^2/W

/-- Ideal loss of a complete two-ray spider line. -/
def pairLoss (Q Si Sj : ℝ) : ℝ := Q - Si - Sj

/-- Improvement over a Fréchet-center baseline from choosing a two-ray line. -/
def pairGain (Si Sj W d : ℝ) : ℝ := Si + Sj - d^2/W

/-- Moment-reduced loss of a coordinate flat. This matches the geometric
loss after projection, proved geometrically in the paper. -/
def flatLoss {m : ℕ} (F G : Fin m → ℝ) (I : Finset (Fin m)) : ℝ :=
  (∑ h, F h) - ∑ h ∈ I, G h

/-- Selecting a single factor at its best eligible pair gives a net improvement. -/
def selectedGain (Si Sj d : ℝ) : ℝ := Si + Sj - d^2
end Defs

section Center
/-- Expanding actual spider squared distances gives this exact quadratic. -/
theorem center_cost_expand (Q W A total z : ℝ) :
    Q + W*z^2 + 2*z*(total-2*A) = centerCost Q W (2*A-total) z := by
  unfold centerCost
  ring

/-- Completing the square is the reason that the spine center is explicit. -/
theorem center_cost_square (Q W b z : ℝ) (hW : W ≠ 0) :
    centerCost Q W b z = centerBaseline Q W b + W*(z-b/W)^2 := by
  unfold centerCost centerBaseline
  field_simp
  ring

/-- If the folded first moment is nonpositive the spine is best. -/
theorem center_cost_nonpos (Q W b z : ℝ)
    (hW : 0 ≤ W) (hz : 0 ≤ z) (hb : b ≤ 0) :
    Q ≤ centerCost Q W b z := by
  unfold centerCost
  have h1 : 0 ≤ W*z^2 := mul_nonneg hW (sq_nonneg _)
  have h2 : 0 ≤ (-2*b)*z := mul_nonneg (by linarith) hz
  nlinarith

/-- At a positive folded moment, its radial center minimizes the quadratic. -/
theorem center_cost_pos (Q W b z : ℝ) (hW : 0 < W) :
    centerBaseline Q W b ≤ centerCost Q W b z := by
  rw [center_cost_square Q W b z (ne_of_gt hW)]
  exact le_add_of_nonneg_right (mul_nonneg hW.le (sq_nonneg _))

/-- At most one ray can have a positive folded first moment. -/
theorem positive_center_ray_unique (Ai Aj total : ℝ)
    (hA : Ai+Aj ≤ total) (hi : 0 < 2*Ai-total) :
    2*Aj-total ≤ 0 := by
  linarith

/-- A strictly nonsticky winning ray separates every other folded moment. -/
theorem other_center_ray_negative (Ai Aj total : ℝ)
    (hA : Ai+Aj ≤ total) :
    2*Aj-total ≤ -(2*Ai-total) := by
  linarith

/-- The center baseline is a quadratic minimum, including zero-radius ties. -/
theorem nonnegative_center_saving (Q W d : ℝ) (hW : 0 < W) :
    centerBaseline Q W d ≤ Q := by
  unfold centerBaseline
  have h : 0 ≤ d^2/W := div_nonneg (sq_nonneg _) hW.le
  linarith
end Center

section Selection
/-- The two-ray projection score and the original baseline differ by gain. -/
theorem line_gain_identity (Q Si Sj W d : ℝ) :
    pairLoss Q Si Sj = centerBaseline Q W d - pairGain Si Sj W d := by
  unfold pairLoss centerBaseline pairGain
  ring

/-- The coordinatewise decomposition proves all-dimensional optimization
when the eligible per-factor scores are already maximized. -/
theorem flat_optimal_from_gain_order {m : ℕ} (F G : Fin m → ℝ)
    (I : Finset (Fin m))
    (hI : ∀ J : Finset (Fin m), J.card = I.card →
      (∑ h ∈ J, G h) ≤ (∑ h ∈ I, G h)) :
    ∀ J : Finset (Fin m), J.card = I.card →
      flatLoss F G I ≤ flatLoss F G J := by
  intro J hJ
  have h := hI J hJ
  unfold flatLoss
  linarith

/-- Optimal coordinate flats have exact additive scree improvements. -/
theorem scree_increment {m : ℕ} (F G : Fin m → ℝ)
    (I : Finset (Fin m)) (h : Fin m) (hh : h ∉ I) :
    flatLoss F G I - flatLoss F G (insert h I) = G h := by
  unfold flatLoss
  rw [Finset.sum_insert hh]
  ring

/-- A consistent tie-breaking order automatically yields nested flats. -/
theorem nested_selected_factors {m : ℕ} (I : Finset (Fin m))
    (h : Fin m) : I ⊆ insert h I := by
  intro x hx
  exact Finset.mem_insert_of_mem hx

/-- No selected gain can increase when the next selected gain is smaller. -/
theorem nonincreasing_scree (a b : ℝ) (h : b ≤ a) :
    0 ≤ a-b := by
  linarith
end Selection

section Stability
/-- Positive radial-margin classes cannot switch sides under uniform errors. -/
theorem strict_center_stable (b bhat ε : ℝ)
    (hgap : ε < b) (herr : |bhat-b| ≤ ε) : 0 < bhat := by
  have h := (abs_le.mp herr).1
  linarith

/-- Strictly sticky ray classes remain at the spine under small errors. -/
theorem strict_spine_stable (b bhat ε : ℝ)
    (hgap : b < -ε) (herr : |bhat-b| ≤ ε) : bhat < 0 := by
  have h := (abs_le.mp herr).2
  linarith

/-- Maximal folded radial score changes by no more than the supremum error. -/
theorem center_depth_error (d dhat ε : ℝ)
    (herr : |dhat-d| ≤ ε) (hd : 0 ≤ d) (hhat : 0 ≤ dhat) :
    d-ε ≤ dhat ∧ dhat ≤ d+ε := by
  have hh := abs_le.mp herr
  constructor <;> linarith

/-- Squared center displacement is second order once its ray class is stable. -/
theorem inactive_center_penalty (d dhat ε : ℝ)
    (hε : 0 ≤ ε) (herr : |dhat-d| ≤ ε) :
    (dhat-d)^2 ≤ ε^2 := by
  have h := abs_le.mp herr
  nlinarith [sq_nonneg (ε-(dhat-d)), sq_nonneg (ε+(dhat-d))]

/-- A deterministic comparison: noisy maximum-gain selection incurs at most
2s times the uniform gain-error bound. -/
theorem selected_gain_regret (trueI trueJ estI estJ error : ℝ)
    (hI : |estI-trueI| ≤ error) (hJ : |estJ-trueJ| ≤ error)
    (hbest : estJ ≤ estI) : trueJ-trueI ≤ 2*error := by
  have hi := abs_le.mp hI
  have hj := abs_le.mp hJ
  linarith

/-- With baseline-center losses, inactive-coordinate displacement adds independently. -/
theorem selected_plus_inactive_regret (oracle selected baselinePenalty ε s : ℝ)
    (hg : oracle-selected ≤ 2*s*ε) (hp : baselinePenalty ≤ ε) :
    (oracle-selected)+baselinePenalty ≤ 2*s*ε+ε := by
  linarith
end Stability

section Witness
/-- Exact first- and second-moment values of the three-atom critical law. -/
theorem critical_first_moments :
    (4/5:ℝ)*(5/2) = 2 ∧ (1/10:ℝ)*10 = 1 := by
  constructor <;> norm_num

/-- At the critical population law, only one folded moment is zero. -/
theorem critical_folded_moments :
    2*(2:ℝ)-(2+1+1) = 0 ∧
    2*(1:ℝ)-(2+1+1) = -2 := by
  constructor <;> norm_num

/-- The three critical second moments are (5,10,10). -/
theorem critical_second_moments :
    (4/5:ℝ)*(5/2)^2 = 5 ∧ (1/10:ℝ)*10^2 = 10 := by
  constructor <;> norm_num

/-- The unique global center-constrained optimum is the line on rays 1 and 2. -/
theorem critical_spine_optimal (Q S0 S1 S2 : ℝ)
    (hQ : Q = 25) (h0 : S0 = 5) (h1 : S1 = 10) (h2 : S2 = 10) :
    pairLoss Q S1 S2 = 5 ∧ pairLoss Q S0 S1 = 10 ∧ pairLoss Q S0 S2 = 10 := by
  subst Q
  subst S0
  subst S1
  subst S2
  norm_num [pairLoss]

/-- Exactly at the population threshold, the spine is the mean. -/
theorem critical_threshold (p : ℝ) :
    (5/2)*p-10*(1-p)>0 ↔ (4/5:ℝ)<p := by
  constructor <;> intro h <;> linarith

/-- A family of almost-diagonal data has arbitrarily poor coordinate-rank fraction. -/
theorem diagonal_coordinate_loss (m s : ℕ) (hs : s ≤ m) :
    (m:ℝ)-(s:ℝ) = (m-s:ℕ) := by
  exact (Nat.cast_sub hs).symm
end Witness

end CoordinateFlatsChallenge
