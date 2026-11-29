module

public import GDLCollision.ClosedKernel
public import GDLCollision.Denominator

@[expose] public section

namespace GDLCollision
noncomputable section

lemma effectiveTail_ge {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp1 : p ≤ 1) (hq1 : q ≤ 1) : q ≤ effectiveTail a p q := by
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)))
    (stemDenom_pos ha ha1 hp1).le)

def numeratorClosed (a p q c rA rB : ℝ) : ℝ :=
  (1-a) * (positiveTailMass a p q * weightedKernel q (effectiveTail a p q) rA rB -
    c * positiveTailMass (a*c) p q * weightedKernel q (effectiveTail (a*c) p q) rA rB)

theorem survivalNumerator_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    survivalNumerator a p q c rA rB = numeratorClosed a p q c rA rB := by
  have hac : 0 ≤ a*c := mul_nonneg ha hc
  have hac1 : a*c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right ha hc1) ha1
  have hs1 := hasSum_weightedKernel hq
    (effectiveTail_ge ha ha1 hp1 hq1.le) (effectiveTail_lt_one ha ha1 hp1 hq1)
    hA hA1 hB hB1
  have hs2 := hasSum_weightedKernel hq
    (effectiveTail_ge hac hac1 hp1 hq1.le) (effectiveTail_lt_one hac hac1 hp1 hq1)
    hA hA1 hB hB1
  have hs := ((hs1.mul_left (positiveTailMass a p q)).sub
    (hs2.mul_left (c * positiveTailMass (a*c) p q))).mul_left (1-a)
  have hf : HasSum (fun m : ℕ => leafWeight rA rB (m+1)*collisionMass a p q c (m+1))
      (numeratorClosed a p q c rA rB) := by
    convert hs using 1
    · funext m
      rw [collisionMass, survivingMoment_eq ha ha1 hp hp1 hq hq1.le hc hc1,
        positiveMoment_closed ha ha1 hp hp1 hq hq1.le,
        positiveMoment_closed hac hac1 hp hp1 hq hq1.le]
      simp only [Nat.cast_add, Nat.cast_one, leafWeight]
      ring1
    · rfl
  exact hf.tsum_eq

/-- The requested conditional expectation, as rational functions, logarithms and dilogarithms. -/
theorem conditionalCollision_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    conditionalCollision a p q c rA rB =
      numeratorClosed a p q c rA rB / denominatorClosed a p q c rA rB := by
  rw [conditionalCollision,
    survivalNumerator_closed ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1,
    survivalDenominator_closed ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1]

lemma weightedKernel_diagonal (q rA rB : ℝ) :
    weightedKernel q q rA rB = weightedGeometric q rA rB := by
  simp [weightedKernel, kernelClosed, weightedGeometric]

theorem conditionalCollision_zero_stem {p q c rA rB : ℝ}
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) : conditionalCollision 0 p q c rA rB = 1 := by
  have hZ := survivalDenominator_pos (a := 0) (by rfl) zero_lt_one hp hp1 hq hq1
    hc hc1 hA hA1 hB hB1
  have hD := survivalDenominator_closed (a := 0) (by rfl) zero_lt_one hp hp1.le hq hq1
    hc hc1.le hA hA1.le hB hB1.le
  rw [hD] at hZ
  rw [conditionalCollision_closed (by rfl) zero_lt_one hp hp1.le hq hq1
    hc hc1.le hA hA1.le hB hB1.le]
  have hND : numeratorClosed 0 p q c rA rB = denominatorClosed 0 p q c rA rB := by
    simp only [numeratorClosed, denominatorClosed, effectiveTail, zero_mul, sub_zero,
      zero_div, add_zero, weightedKernel_diagonal]
  rw [hND, div_self (ne_of_gt hZ)]

end
end GDLCollision
