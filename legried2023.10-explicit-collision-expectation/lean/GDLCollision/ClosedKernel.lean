module

public import GDLCollision.Analytic

@[expose] public section

namespace GDLCollision
noncomputable section

/-- A closed form for the collision kernel, including its diagonal. -/
def kernelClosed (q w z : ℝ) : ℝ :=
  if w = q then z / (1 - q * z)
  else 2 * q / (w - q) ^ 2 * (dilog (q * z) - dilog (w * z)) -
    (q + w) / (w * (w - q)) * Real.log (1 - w * z)

lemma abs_mul_lt_one {x z : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : |x * z| < 1 := by
  rw [abs_of_nonneg (mul_nonneg hx hz)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hx hz1) hx1

theorem hasSum_kernelClosed {q w z : ℝ} (hq : 0 ≤ q) (hqw : q ≤ w)
    (hw1 : w < 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun m : ℕ => momentCoeff q w m * z ^ (m + 1) / ((m : ℝ) + 1) ^ 2)
      (kernelClosed q w z) := by
  have hqz := abs_mul_lt_one hq (lt_of_le_of_lt hqw hw1) hz hz1
  by_cases he : w = q
  · subst w
    simpa [kernelClosed] using hasSum_kernel_diagonal q z hqz
  · have hw : 0 < w := lt_of_le_of_lt hq (lt_of_le_of_ne hqw (Ne.symm he))
    have hwz := abs_mul_lt_one hw.le hw1 hz hz1
    simpa only [kernelClosed, if_neg he] using
      hasSum_kernel q w z (ne_of_gt hw) (sub_ne_zero.mpr he) hqz hwz

/-- Inclusion-exclusion over the two sister species. -/
def weightedKernel (q w rA rB : ℝ) : ℝ :=
  kernelClosed q w 1 - kernelClosed q w rA - kernelClosed q w rB +
    kernelClosed q w (rA * rB)

theorem hasSum_weightedKernel {q w rA rB : ℝ} (hq : 0 ≤ q) (hqw : q ≤ w)
    (hw1 : w < 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1) (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    HasSum (fun m : ℕ => ((1-rA^(m+1))*(1-rB^(m+1))) * momentCoeff q w m /
      ((m : ℝ) + 1) ^ 2) (weightedKernel q w rA rB) := by
  have hAB : 0 ≤ rA * rB := mul_nonneg hA hB
  have hAB1 : rA * rB ≤ 1 := le_trans (mul_le_of_le_one_right hA hB1) hA1
  have hs := (((hasSum_kernelClosed hq hqw hw1 (show (0 : ℝ) ≤ 1 by exact zero_le_one)
    (show (1 : ℝ) ≤ 1 by rfl)).sub
    (hasSum_kernelClosed hq hqw hw1 hA hA1)).sub
    (hasSum_kernelClosed hq hqw hw1 hB hB1)).add
    (hasSum_kernelClosed hq hqw hw1 hAB hAB1)
  convert hs using 1
  · funext m
    simp only [one_pow, mul_one, mul_pow]
    ring1
  · rfl

end
end GDLCollision
