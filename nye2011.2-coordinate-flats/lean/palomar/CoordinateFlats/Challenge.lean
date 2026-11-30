import Mathlib

noncomputable section
namespace CoordinateFlatsChallenge
section Definitions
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
end Definitions

theorem center_cost_expand (Q W A total z : ℝ) :
    Q + W*z^2 + 2*z*(total-2*A) = centerCost Q W (2*A-total) z := by
  sorry

theorem center_cost_square (Q W b z : ℝ) (hW : W ≠ 0) :
    centerCost Q W b z = centerBaseline Q W b + W*(z-b/W)^2 := by
  sorry

theorem center_cost_nonpos (Q W b z : ℝ)
    (hW : 0 ≤ W) (hz : 0 ≤ z) (hb : b ≤ 0) :
    Q ≤ centerCost Q W b z := by
  sorry

theorem center_cost_pos (Q W b z : ℝ) (hW : 0 < W) :
    centerBaseline Q W b ≤ centerCost Q W b z := by
  sorry

theorem positive_center_ray_unique (Ai Aj total : ℝ)
    (hA : Ai+Aj ≤ total) (hi : 0 < 2*Ai-total) :
    2*Aj-total ≤ 0 := by
  sorry

theorem other_center_ray_negative (Ai Aj total : ℝ)
    (hA : Ai+Aj ≤ total) :
    2*Aj-total ≤ -(2*Ai-total) := by
  sorry

theorem nonnegative_center_saving (Q W d : ℝ) (hW : 0 < W) :
    centerBaseline Q W d ≤ Q := by
  sorry

theorem line_gain_identity (Q Si Sj W d : ℝ) :
    pairLoss Q Si Sj = centerBaseline Q W d - pairGain Si Sj W d := by
  sorry

theorem flat_optimal_from_gain_order {m : ℕ} (F G : Fin m → ℝ)
    (I : Finset (Fin m))
    (hI : ∀ J : Finset (Fin m), J.card = I.card →
      (∑ h ∈ J, G h) ≤ (∑ h ∈ I, G h)) :
    ∀ J : Finset (Fin m), J.card = I.card →
      flatLoss F I G ≤ flatLoss F J G := by
  sorry

theorem scree_increment {m : ℕ} (F G : Fin m → ℝ)
    (I : Finset (Fin m)) (h : Fin m) (hh : h ∉ I) :
    flatLoss F I G - flatLoss F (insert h I) G = G h := by
  sorry

theorem nested_selected_factors {m : ℕ} (I : Finset (Fin m))
    (h : Fin m) : I ⊆ insert h I := by
  sorry

theorem nonincreasing_scree (a b : ℝ) (h : b ≤ a) :
    0 ≤ a-b := by
  sorry

theorem strict_center_stable (b bhat ε : ℝ)
    (hgap : ε < b) (herr : |bhat-b| ≤ ε) : 0 < bhat := by
  sorry

theorem strict_spine_stable (b bhat ε : ℝ)
    (hgap : b < -ε) (herr : |bhat-b| ≤ ε) : bhat < 0 := by
  sorry

theorem center_depth_error (d dhat ε : ℝ)
    (herr : |dhat-d| ≤ ε) (hd : 0 ≤ d) (hhat : 0 ≤ dhat) :
    d-ε ≤ dhat ∧ dhat ≤ d+ε := by
  sorry

theorem inactive_center_penalty (d dhat ε : ℝ)
    (hε : 0 ≤ ε) (herr : |dhat-d| ≤ ε) :
    (dhat-d)^2 ≤ ε^2 := by
  sorry

theorem selected_gain_regret (trueI trueJ estI estJ error : ℝ)
    (hI : |estI-trueI| ≤ error) (hJ : |estJ-trueJ| ≤ error)
    (hbest : estJ ≤ estI) : trueJ-trueI ≤ 2*error := by
  sorry

theorem selected_plus_inactive_regret (oracle selected baselinePenalty ε s : ℝ)
    (hg : oracle-selected ≤ 2*s*ε) (hp : baselinePenalty ≤ ε) :
    (oracle-selected)+baselinePenalty ≤ 2*s*ε+ε := by
  sorry

theorem critical_first_moments :
    (4/5:ℝ)*(5/2) = 2 ∧ (1/10:ℝ)*10 = 1 := by
  sorry

theorem critical_folded_moments :
    2*(2:ℝ)-(2+1+1) = 0 ∧
    2*(1:ℝ)-(2+1+1) = -2 := by
  sorry

theorem critical_second_moments :
    (4/5:ℝ)*(5/2)^2 = 5 ∧ (1/10:ℝ)*10^2 = 10 := by
  sorry

theorem critical_spine_optimal (Q S0 S1 S2 : ℝ)
    (hQ : Q = 25) (h0 : S0 = 5) (h1 : S1 = 10) (h2 : S2 = 10) :
    pairLoss Q S1 S2 = 5 ∧ pairLoss Q S0 S1 = 10 ∧ pairLoss Q S0 S2 = 10 := by
  sorry

theorem critical_threshold (p : ℝ) :
    (5/2)*p-10*(1-p)>0 ↔ (4/5:ℝ)<p := by
  sorry

theorem diagonal_coordinate_loss (m s : ℕ) (hs : s ≤ m) :
    (m:ℝ)-(s:ℝ) = (m-s:ℕ) := by
  sorry

end CoordinateFlatsChallenge
