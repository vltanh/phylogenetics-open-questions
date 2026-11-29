module

public import GDLCollision.Survival

@[expose] public section
namespace GDLCollision

noncomputable def weightedGeometric (w rA rB : ℝ) : ℝ :=
  1/(1-w)-rA/(1-w*rA)-rB/(1-w*rB)+(rA*rB)/(1-w*(rA*rB))

lemma hasSum_weightedGeometric {w rA rB : ℝ} (hw : 0 ≤ w) (hw1 : w < 1)
    (hA : 0 ≤ rA) (hA1 : rA ≤ 1) (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    HasSum (fun m : ℕ => leafWeight rA rB (m+1)*w^m) (weightedGeometric w rA rB) := by
  have hwA0 : 0 ≤ w*rA := mul_nonneg hw hA
  have hwA1 : w*rA < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hw hA1) hw1
  have hwB0 : 0 ≤ w*rB := mul_nonneg hw hB
  have hwB1 : w*rB < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hw hB1) hw1
  have hAB0 : 0 ≤ rA*rB := mul_nonneg hA hB
  have hAB1 : rA*rB ≤ 1 := le_trans (mul_le_of_le_one_right hA hB1) hA1
  have hwAB0 : 0 ≤ w*(rA*rB) := mul_nonneg hw hAB0
  have hwAB1 : w*(rA*rB) < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hw hAB1) hw1
  have hs := (((hasSum_geometric_of_lt_one hw hw1).sub
    ((hasSum_geometric_of_lt_one hwA0 hwA1).mul_left rA)).sub
    ((hasSum_geometric_of_lt_one hwB0 hwB1).mul_left rB)).add
    ((hasSum_geometric_of_lt_one hwAB0 hwAB1).mul_left (rA*rB))
  convert hs using 1
  · funext m
    simp only [leafWeight, mul_pow, pow_succ]
    ring1
  · unfold weightedGeometric
    simp only [div_eq_mul_inv]
    ring1

noncomputable def denominatorClosed (a p q c rA rB : ℝ) : ℝ :=
  (1-a)*(positiveTailMass a p q*weightedGeometric (effectiveTail a p q) rA rB -
    c*positiveTailMass (a*c) p q*weightedGeometric (effectiveTail (a*c) p q) rA rB)

theorem survivalDenominator_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    survivalDenominator a p q c rA rB = denominatorClosed a p q c rA rB := by
  have hac : 0 ≤ a*c := mul_nonneg ha hc
  have hac1 : a*c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right ha hc1) ha1
  have hs1 := hasSum_weightedGeometric
    (effectiveTail_nonneg ha ha1 hp1 hq hq1.le) (effectiveTail_lt_one ha ha1 hp1 hq1)
    hA hA1 hB hB1
  have hs2 := hasSum_weightedGeometric
    (effectiveTail_nonneg hac hac1 hp1 hq hq1.le) (effectiveTail_lt_one hac hac1 hp1 hq1)
    hA hA1 hB hB1
  have hs := ((hs1.mul_left (positiveTailMass a p q)).sub
    (hs2.mul_left (c*positiveTailMass (a*c) p q))).mul_left (1-a)
  have hf : HasSum (fun m : ℕ => leafWeight rA rB (m+1)*survivingMass a p q c (m+1))
      (denominatorClosed a p q c rA rB) := by
    convert hs using 1
    · funext m
      rw [survivingMass_eq ha ha1 hp hp1 hq hq1.le hc hc1,
        positiveMass_closed ha ha1 hp hp1 hq hq1.le,
        positiveMass_closed hac hac1 hp hp1 hq hq1.le]
      ring1
    · rfl
  exact hf.tsum_eq

end GDLCollision
