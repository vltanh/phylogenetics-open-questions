module

public import GDLCollision.Numerator
public import GDLCollision.Tail

@[expose] public section

open scoped BigOperators
namespace GDLCollisionChallenge

open GDLCollision

theorem positiveMass_closed {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    positiveMass a p q (s+1) = positiveTailMass a p q * (effectiveTail a p q)^s := by
  exact GDLCollision.positiveMass_closed ha ha1 hp hp1 hq hq1 s

theorem positiveMoment_closed {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    positiveMoment a p q (s+1) =
      positiveTailMass a p q * momentCoeff q (effectiveTail a p q) s := by
  exact GDLCollision.positiveMoment_closed ha ha1 hp hp1 hq hq1 s

theorem survivalDenominator_lower {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    (1-a)*(1-p)*(1-q)*(1-c)*(1-rA)*(1-rB) ≤ survivalDenominator a p q c rA rB := by
  exact GDLCollision.survivalDenominator_lower ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1

theorem survivalDenominator_pos {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) :
    0 < survivalDenominator a p q c rA rB := by
  exact GDLCollision.survivalDenominator_pos ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1

theorem conditionalCollision_bounds {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) :
    0 ≤ conditionalCollision a p q c rA rB ∧ conditionalCollision a p q c rA rB ≤ 1 := by
  exact GDLCollision.conditionalCollision_bounds ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1

theorem survivalDenominator_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    survivalDenominator a p q c rA rB = denominatorClosed a p q c rA rB := by
  exact GDLCollision.survivalDenominator_closed ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1

theorem survivalNumerator_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    survivalNumerator a p q c rA rB = numeratorClosed a p q c rA rB := by
  exact GDLCollision.survivalNumerator_closed ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1

theorem conditionalCollision_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    conditionalCollision a p q c rA rB =
      numeratorClosed a p q c rA rB / denominatorClosed a p q c rA rB := by
  exact GDLCollision.conditionalCollision_closed ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1

theorem conditionalCollision_zero_stem {p q c rA rB : ℝ}
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) : conditionalCollision 0 p q c rA rB = 1 := by
  exact GDLCollision.conditionalCollision_zero_stem hp hp1 hq hq1 hc hc1 hA hA1 hB hB1

theorem conditionalCollision_tail {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) (M : ℕ) :
    0 ≤ conditionalCollision a p q c rA rB-partialCollision a p q c rA rB M ∧
    conditionalCollision a p q c rA rB-partialCollision a p q c rA rB M ≤
      ((1-a)*positiveTailMass a p q)*(effectiveTail a p q)^M /
        ((1-effectiveTail a p q)*survivalDenominator a p q c rA rB) := by
  exact GDLCollision.conditionalCollision_tail ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1 M

end GDLCollisionChallenge
