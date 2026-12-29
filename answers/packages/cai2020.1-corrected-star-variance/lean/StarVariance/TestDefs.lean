module
public import StarVariance.ScoreDefs

@[expose] public noncomputable section
namespace StarVariance

def pearson (m : ℕ) (c : ℝ) (a : Counts) : Bool :=
  decide (((3 * (∑ i, (a i : ℚ)^2) - (m : ℚ)^2 : ℚ) : ℝ) > m*c)

def calibratedCut : ℝ := 2*Real.log 20

def tableVar (n m : ℕ) (r : ℚ) (c : ℝ) : ℚ :=
  let rule := pearson m c
  starVariance n (1/20) (outlierMean m rule)
    (outlierJoint m (correlationJoint r) rule) (outlierJoint m joint3 rule)

def minimumGap (n : ℕ) (s r : ℚ) : ℚ :=
  (3*((n:ℚ)-4)*((n:ℚ)-5)) * ((r^2-s^2)/8 * (3*(1/72:ℚ)^24)^2) / ((1/20)*(1-1/20))

end StarVariance
