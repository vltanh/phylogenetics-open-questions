module

public import OrderedDisplays.Process
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Quartet

abbrev Arm := Fin 3
abbrev Pattern := Bool × (Arm → Bool)
abbrev Noise := Bool × (Arm → Bool) × (Arm → Bool) × Bool

/-- Attenuations on the inner arms, outer arms and possible pendant attachments. -/
structure Tripod where
  inner : Arm → ℝ
  outer : Arm → ℝ
  tip : Arm → ℝ
  innerOpen : ∀ i, 0 < inner i ∧ inner i < 1
  outerOpen : ∀ i, 0 < outer i ∧ outer i < 1
  tipOpen : ∀ i, 0 < tip i ∧ tip i < 1

def sign (b : Bool) : ℝ := if b then -1 else 1

def spinMass (z : ℝ) (b : Bool) : ℝ := (1 + z * sign b)/2

def armMass (z : Arm → ℝ) (s : Arm → Bool) : ℝ := ∏ i, spinMass (z i) (s i)

/-- The new taxon attaches between the inner and outer segments of arm j. -/
def sample (j : Arm) (h : Noise) : Pattern :=
  (Bool.xor (Bool.xor h.1 (h.2.1 j)) h.2.2.2,
    fun i => Bool.xor (Bool.xor h.1 (h.2.1 i)) (h.2.2.1 i))

def Tripod.weight (A : Tripod) (j : Arm) (h : Noise) : ℝ :=
  spinMass 0 h.1 * armMass A.inner h.2.1 * armMass A.outer h.2.2.1 *
    spinMass (A.tip j) h.2.2.2

def Tripod.column (A : Tripod) (j : Arm) (x : Pattern) : ℝ :=
  ∑ h, A.weight j h * atom x (sample j h)

def Tripod.emissions (A : Tripod) : Matrix Pattern Arm ℝ := fun x i => A.column i x

def Tripod.first (A : Tripod) (p q r s : ℝ) : Hierarchy (Pattern → ℝ) :=
  .fork p r (.leaf (A.column 0)) (.fork q s (.leaf (A.column 2)) (.leaf (A.column 1)))

def Tripod.second (A : Tripod) (p q r s : ℝ) : Hierarchy (Pattern → ℝ) :=
  .fork p r (.fork q s (.leaf (A.column 0)) (.leaf (A.column 2))) (.leaf (A.column 1))

namespace Tripod

def displayedJ (t : Hierarchy Arm) (k : ℕ) : Matrix Arm Arm ℝ := fun i j => joint k i j t

def siteJ (A : Tripod) (t : Hierarchy Arm) (k : ℕ) :=
  A.emissions * displayedJ t k * A.emissions.transpose

end Tripod

end Quartet

end OrderedDisplays
