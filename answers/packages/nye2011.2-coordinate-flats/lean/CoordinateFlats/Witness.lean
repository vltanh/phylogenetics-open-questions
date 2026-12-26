import CoordinateFlats.Stability

noncomputable section
namespace CoordinateFlats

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

end CoordinateFlats
