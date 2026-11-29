module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

@[expose] public section

open scoped BigOperators
open Finset

-- BEGIN SHARED DEFINITIONS
namespace GDLCollision

noncomputable section

noncomputable def offspring (p q : ℝ) : ℕ → ℝ
  | 0 => p
  | k + 1 => (1-p)*(1-q)*q^k

noncomputable def familyMass (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | n+1, s => ∑ j ∈ Finset.range (s+1), offspring p q j * familyMass p q n (s-j)

noncomputable def familyMoment (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, s => ∑ j ∈ Finset.range (s+1), offspring p q j *
      ((j:ℝ)^2 * familyMass p q n (s-j) + familyMoment p q n (s-j))

noncomputable def mixtureMass (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMass p q n s

noncomputable def mixtureMoment (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMoment p q n s

noncomputable def positiveMoment (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMoment p q (n+1) s

noncomputable def positiveMass (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMass p q (n+1) s

noncomputable def survivingMoment (a p q c : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, (1-a)*a^n*(1-c^(n+1))*familyMoment p q (n+1) s

noncomputable def collisionMass (a p q c : ℝ) (s : ℕ) : ℝ :=
  survivingMoment a p q c s / (s:ℝ)^2

def weightedConvolution (q w : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * w ^ j * q ^ (m - j)

def momentCoeff (q w : ℝ) (m : ℕ) : ℝ :=
  2 * weightedConvolution q w m - ((m : ℝ) + 1) * w ^ m

def dilog (x : ℝ) : ℝ := ∑' m : ℕ, x ^ (m + 1) / ((m : ℝ) + 1) ^ 2

def kernelSeries (q w z : ℝ) : ℝ :=
  ∑' m : ℕ, momentCoeff q w m * z ^ (m + 1) / ((m : ℝ) + 1) ^ 2

noncomputable def effectiveTail (a p q : ℝ) : ℝ :=
  q + a*((1-p)*(1-q))/(1-a*p)

noncomputable def positiveTailMass (a p q : ℝ) : ℝ :=
  (1-p)*(1-q)/(1-a*p)^2

noncomputable def survivingMass (a p q c : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, (1-a)*a^n*(1-c^(n+1))*familyMass p q (n+1) s

noncomputable def leafWeight (rA rB : ℝ) (s : ℕ) : ℝ := (1-rA^s)*(1-rB^s)

noncomputable def survivalDenominator (a p q c rA rB : ℝ) : ℝ :=
  ∑' m : ℕ, leafWeight rA rB (m+1)*survivingMass a p q c (m+1)

noncomputable def survivalNumerator (a p q c rA rB : ℝ) : ℝ :=
  ∑' m : ℕ, leafWeight rA rB (m+1)*collisionMass a p q c (m+1)

noncomputable def conditionalCollision (a p q c rA rB : ℝ) : ℝ :=
  survivalNumerator a p q c rA rB / survivalDenominator a p q c rA rB

noncomputable def weightedGeometric (w rA rB : ℝ) : ℝ :=
  1/(1-w)-rA/(1-w*rA)-rB/(1-w*rB)+(rA*rB)/(1-w*(rA*rB))

noncomputable def denominatorClosed (a p q c rA rB : ℝ) : ℝ :=
  (1-a)*(positiveTailMass a p q*weightedGeometric (effectiveTail a p q) rA rB -
    c*positiveTailMass (a*c) p q*weightedGeometric (effectiveTail (a*c) p q) rA rB)

noncomputable def partialCollision (a p q c rA rB : ℝ) (M : ℕ) : ℝ :=
  (∑ m ∈ Finset.range M, leafWeight rA rB (m+1)*collisionMass a p q c (m+1)) /
    survivalDenominator a p q c rA rB

def kernelClosed (q w z : ℝ) : ℝ :=
  if w = q then z / (1 - q * z)
  else 2 * q / (w - q) ^ 2 * (dilog (q * z) - dilog (w * z)) -
    (q + w) / (w * (w - q)) * Real.log (1 - w * z)

def weightedKernel (q w rA rB : ℝ) : ℝ :=
  kernelClosed q w 1 - kernelClosed q w rA - kernelClosed q w rB +
    kernelClosed q w (rA * rB)

def numeratorClosed (a p q c rA rB : ℝ) : ℝ :=
  (1-a) * (positiveTailMass a p q * weightedKernel q (effectiveTail a p q) rA rB -
    c * positiveTailMass (a*c) p q * weightedKernel q (effectiveTail (a*c) p q) rA rB)

end
end GDLCollision
-- END SHARED DEFINITIONS

namespace GDLCollisionChallenge

open GDLCollision

theorem positiveMass_closed {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    positiveMass a p q (s+1) = positiveTailMass a p q * (effectiveTail a p q)^s := by
  sorry

theorem positiveMoment_closed {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    positiveMoment a p q (s+1) =
      positiveTailMass a p q * momentCoeff q (effectiveTail a p q) s := by
  sorry

theorem survivalDenominator_lower {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    (1-a)*(1-p)*(1-q)*(1-c)*(1-rA)*(1-rB) ≤ survivalDenominator a p q c rA rB := by
  sorry

theorem survivalDenominator_pos {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) :
    0 < survivalDenominator a p q c rA rB := by
  sorry

theorem conditionalCollision_bounds {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) :
    0 ≤ conditionalCollision a p q c rA rB ∧ conditionalCollision a p q c rA rB ≤ 1 := by
  sorry

theorem survivalDenominator_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    survivalDenominator a p q c rA rB = denominatorClosed a p q c rA rB := by
  sorry

theorem survivalNumerator_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    survivalNumerator a p q c rA rB = numeratorClosed a p q c rA rB := by
  sorry

theorem conditionalCollision_closed {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    conditionalCollision a p q c rA rB =
      numeratorClosed a p q c rA rB / denominatorClosed a p q c rA rB := by
  sorry

theorem conditionalCollision_zero_stem {p q c rA rB : ℝ}
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) : conditionalCollision 0 p q c rA rB = 1 := by
  sorry

theorem conditionalCollision_tail {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) (M : ℕ) :
    0 ≤ conditionalCollision a p q c rA rB-partialCollision a p q c rA rB M ∧
    conditionalCollision a p q c rA rB-partialCollision a p q c rA rB M ≤
      ((1-a)*positiveTailMass a p q)*(effectiveTail a p q)^M /
        ((1-effectiveTail a p q)*survivalDenominator a p q c rA rB) := by
  sorry

end GDLCollisionChallenge
