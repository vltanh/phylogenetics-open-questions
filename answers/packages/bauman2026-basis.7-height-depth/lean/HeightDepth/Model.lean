module

public import Mathlib

public section

open scoped BigOperators Matrix

namespace HeightDepth

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving DecidableEq

def leaves : Shape → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def height : Shape → ℕ
  | .leaf => 0
  | .fork a b => 1 + max (height a) (height b)

def depthCount : Shape → ℕ → ℕ
  | .leaf, 0 => 1
  | .leaf, _+1 => 0
  | .fork _ _, 0 => 0
  | .fork a b, d+1 => depthCount a d + depthCount b d

def heightCount (m h : ℕ) : Shape → ℕ
  | .leaf => 0
  | .fork a b =>
      heightCount m h a + heightCount m h b +
        if leaves a + leaves b = m ∧ 1 + max (height a) (height b) = h then 1 else 0

def internalInverse : Shape → ℚ
  | .leaf => 0
  | .fork a b =>
      internalInverse a + internalInverse b + 1 / (height (.fork a b) : ℚ)

def bOne (t : Shape) : ℚ :=
  internalInverse t - 1 / (height t : ℚ)

def bTwo : Shape → ℚ
  | .leaf => 0
  | .fork a b => 1 + (bTwo a + bTwo b) / 2

def depthSum (t : Shape) : ℚ :=
  ∑ d ∈ Finset.range (leaves t), (d : ℚ) * depthCount t d

def depthSquareSum (t : Shape) : ℚ :=
  ∑ d ∈ Finset.range (leaves t), (d : ℚ)^2 * depthCount t d

def depthVariance (t : Shape) : ℚ :=
  depthSquareSum t / (leaves t : ℚ) - (depthSum t / (leaves t : ℚ))^2

def depthAffine (w : ℕ → ℝ) (c : ℝ) (t : Shape) : ℝ :=
  c + ∑ d ∈ Finset.range (leaves t), w d * depthCount t d

def depthQuadratic (linear : ℕ → ℚ) (square : ℕ → ℕ → ℚ) (t : Shape) : ℚ :=
  (∑ d ∈ Finset.range (leaves t), linear d * depthCount t d) +
  ∑ d ∈ Finset.range (leaves t), ∑ e ∈ Finset.range (leaves t),
    square d e * (depthCount t d : ℚ) * depthCount t e

def shapesWithin : ℕ → Finset Shape
  | 0 => {.leaf}
  | h+1 => insert .leaf
      ((shapesWithin h ×ˢ shapesWithin h).image (fun p => .fork p.1 p.2))

def shapes (n : ℕ) : Finset Shape :=
  (shapesWithin n).filter (fun t => leaves t = n)

def mass : Shape → ℚ
  | .leaf => 1
  | .fork a b => mass a * mass b / ((leaves a : ℚ) + leaves b - 1)

def evalMoment {d : ℕ} (alpha : Fin d → ℕ) (x : Fin d → ℚ) : ℚ :=
  ∏ j, (x j) ^ alpha j

def truncatedHeightMoment {d : ℕ} (v : Shape → Fin d → ℚ)
    (n h : ℕ) (alpha : Fin d → ℕ) : ℚ :=
  ∑ t ∈ (shapes n).filter (fun x => height x ≤ h), mass t * evalMoment alpha (v t)

def rootChildSum {d : ℕ} (v : Shape → Fin d → ℚ) : Shape → Fin d → ℚ
  | .leaf => 0
  | .fork a b => v a + v b

def childPairMean {d : ℕ} (v : Shape → Fin d → ℚ)
    (n h : ℕ) (alpha : Fin d → ℕ) : ℚ :=
  ((n : ℚ) - 1)⁻¹ * ∑ i ∈ Finset.Icc 1 (n-1),
    ∑ a ∈ (shapes i).filter (fun t => height t ≤ h),
      ∑ b ∈ (shapes (n-i)).filter (fun t => height t ≤ h),
        mass a * mass b * evalMoment alpha (v a + v b)

end HeightDepth
