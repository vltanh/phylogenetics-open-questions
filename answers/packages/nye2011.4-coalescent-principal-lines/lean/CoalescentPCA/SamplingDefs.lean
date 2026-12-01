import CoalescentPCA.Defs

noncomputable section
namespace CoalescentPCA

/-- The literal centered, square-root-normalized vector sum. -/
def normalizedSum {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) (m : E) (n : ℕ) (ω : Ω) : E :=
  (Real.sqrt (n : ℝ))⁻¹ • ((∑ k ∈ Finset.range n, X k ω) - (n : ℝ) • m)

/-- A two-atom statistic driven by a measurable majority event. -/
def binaryScore {Ω : Type*} (A : Set Ω) (v0 v1 : ℝ) : Ω → ℝ := by
  classical
  exact fun ω => if ω ∈ A then v1 else v0

/-- The correct centered bootstrap increment at a nonzero observed contrast. -/
def shiftedFold (sign a b a' b' : ℝ) : ℝ :=
  a' + sign * (|b + b'| - |b|)

end CoalescentPCA
end
