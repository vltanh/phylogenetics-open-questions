module

public import LogDetBound.RangeDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unitVector (ι : Type*) : ι → ℝ := fun _ => 1

def contrast (i j : ι) : ι → ℝ := Pi.single i 1 - Pi.single j 1

def meanProj (ι : Type*) [Fintype ι] : Mat ι :=
  (Fintype.card ι : ℝ)⁻¹ • vecMulVec (unitVector ι) (unitVector ι)

def fastProj (i j : ι) : Mat ι :=
  (1/2 : ℝ) • vecMulVec (contrast i j) (contrast i j)

def slowProj (i j : ι) : Mat ι := 1 - meanProj ι - fastProj i j

def kernel (i j : ι) (x y : ℝ) : Mat ι :=
  meanProj ι + x • fastProj i j + y • slowProj i j

/-- The rate normalization uses the negative trace as a clock multiplier. -/
def generator (i j : ι) (e : ℝ) : Mat ι := -fastProj i j - e • slowProj i j

def scale (m : ℕ) (e : ℝ) : ℝ := 1 + (m : ℝ)*e

def uniform (ι : Type*) [Fintype ι] : ι → ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • unitVector ι

end

end LogDetBound
