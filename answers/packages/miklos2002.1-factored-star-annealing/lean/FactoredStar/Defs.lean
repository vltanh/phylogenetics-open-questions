import Mathlib

set_option autoImplicit false

noncomputable section

namespace FactoredStar

abbrev Mask (k : ℕ) := Fin k → Bool
abbrev Kernel (k : ℕ) := Fin k → Bool → Bool → ℝ
abbrev Prefix (k : ℕ) := Fin k → ℕ

def emptyMask (k : ℕ) : Mask k := fun _ => false

def fullMask (k : ℕ) : Mask k := fun _ => true

def advance {k : ℕ} («prefix» : Prefix k) (h : Mask k) : Prefix k :=
  fun i => «prefix» i + if h i then 1 else 0

def setBit {k : ℕ} (mask : Mask k) (i : Fin k) (bit : Bool) : Mask k :=
  fun j => if j = i then bit else mask j

structure BranchWeights where
  extinct : ℝ
  deadOneChild : ℝ
  survivesNoChild : ℝ
  extension : ℝ

def invisibleFactor {k : ℕ} (rho : ℝ) (branch : Fin k → BranchWeights) : ℝ :=
  rho * ∏ i, (branch i).extinct

def closure {k : ℕ} (rho : ℝ) (branch : Fin k → BranchWeights) : ℝ :=
  (1 - invisibleFactor rho branch)⁻¹

def initialWeight {k : ℕ} (rho : ℝ) (branch : Fin k → BranchWeights) : ℝ :=
  (1 - rho) * ∏ i, (1 - (branch i).extension)

def freshSurvivor {k : ℕ} (rho : ℝ) (branch : Fin k → BranchWeights)
    (h : Mask k) (prunedEmission : ℝ) : ℝ :=
  closure rho branch * rho * prunedEmission *
    ∏ i, if h i then (branch i).survivesNoChild else (branch i).extinct

def freshNewborn {k : ℕ} (rho : ℝ) (branch : Fin k → BranchWeights) (h : Mask k) : ℝ :=
  closure rho branch * rho *
    ∏ i, if h i then (branch i).deadOneChild else (branch i).extinct

def survivorKernel {k : ℕ} (branch : Fin k → BranchWeights) : Kernel k :=
  fun i g h =>
    if h then
      if g then (branch i).extension else (branch i).deadOneChild / (branch i).extinct
    else 1

def newbornKernel {k : ℕ} (branch : Fin k → BranchWeights) : Kernel k :=
  fun i g h => if h then if g then (branch i).extension else 0 else 1

def kernelWeight {k : ℕ} (kernel : Kernel k) (g h : Mask k) : ℝ :=
  ∏ i, kernel i (g i) (h i)

def successorWeight {k : ℕ} (kernel : Kernel k) (g h : Mask k)
    (newbornEmission : ℝ) : ℝ :=
  newbornEmission * kernelWeight kernel g h

/-- A mortal family's branch factor with a specified number of visible newborn descendants. -/
def familyBranch (branch : BranchWeights) (survives : Bool) (newbornCount : ℕ) : ℝ :=
  if survives then branch.survivesNoChild * branch.extension ^ newbornCount
  else match newbornCount with
    | 0 => branch.extinct
    | n + 1 => branch.deadOneChild * branch.extension ^ n

/-- Charge zero offspring initially. After a first newborn, all remaining factors are extensions. -/
def chargedBranch (branch : BranchWeights) (survives : Bool) (newbornCount : ℕ) : ℝ :=
  let baseline := if survives then branch.survivesNoChild else branch.extinct
  match newbornCount with
    | 0 => baseline
    | n + 1 =>
      let first := if survives then branch.extension else branch.deadOneChild / branch.extinct
      baseline * first * branch.extension ^ n

def explicitTransform {k : ℕ} (kernel : Kernel k) (values : Mask k → ℝ)
    (out : Mask k) : ℝ :=
  ∑ g : Mask k, values g * kernelWeight kernel g out

def contractBit {k : ℕ} (kernel : Kernel k) (i : Fin k)
    (values : Mask k → ℝ) (out : Mask k) : ℝ :=
  values (setBit out i false) * kernel i false (out i) +
  values (setBit out i true) * kernel i true (out i)

def stagedTransform {k : ℕ} (kernel : Kernel k) (values : Mask k → ℝ) : Mask k → ℝ :=
  (List.finRange k).foldl (fun slice i => contractBit kernel i slice) values

structure MaxCount where
  weight : ℝ
  count : ℕ

def impossible : MaxCount := ⟨0, 0⟩

def tallyOne (weight : ℝ) : MaxCount :=
  if 0 < weight then ⟨weight, 1⟩ else impossible

def chooseMax (left right : MaxCount) : MaxCount :=
  if left.weight < right.weight then right
  else if right.weight < left.weight then left
  else ⟨left.weight, left.count + right.count⟩

def extendMax (left right : MaxCount) : MaxCount :=
  if left.count = 0 ∨ right.count = 0 then impossible
  else ⟨left.weight * right.weight, left.count * right.count⟩

def maxCountSlice {k : ℕ} (kernel : Kernel k) (i : Fin k)
    (values : Mask k → MaxCount) (out : Mask k) : MaxCount :=
  chooseMax
    (extendMax (values (setBit out i false)) (tallyOne (kernel i false (out i))))
    (extendMax (values (setBit out i true)) (tallyOne (kernel i true (out i))))

def stagedMaxCount {k : ℕ} (kernel : Kernel k) (values : Mask k → MaxCount) : Mask k → MaxCount :=
  (List.finRange k).foldl (fun slice i => maxCountSlice kernel i slice) values

def basicMaxCount {k : ℕ} (kernel : Kernel k) (values : Mask k → MaxCount)
    (out : Mask k) : MaxCount := by
  classical
  exact ((Finset.univ : Finset (Mask k)).toList.map
    (fun g => extendMax (values g) (tallyOne (kernelWeight kernel g out)))).foldl
      chooseMax impossible

def naturalKernelPower {k : ℕ} (kernel : Kernel k) (exponent : ℕ) : Kernel k :=
  fun i g h => kernel i g h ^ exponent

def projectedTransform {k : ℕ} (kernel : Kernel k) (values : Mask k → ℝ)
    (renewal : ℝ) (m : ℕ) (out : Mask k) : ℝ :=
  ∑ g : Mask k, values g * (renewal + kernelWeight kernel g out) ^ m

def binomialTransform {k : ℕ} (kernel : Kernel k) (values : Mask k → ℝ)
    (renewal : ℝ) (m : ℕ) (out : Mask k) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (Nat.choose m j : ℝ) * renewal ^ (m - j) *
      stagedTransform (naturalKernelPower kernel j) values out

def countChoices {n : ℕ} (flags : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => flags i = true).card

def poweredMass {A : Type} [Fintype A] (weight : A → ℝ) (tau : ℝ)
    (event : Finset A) : ℝ :=
  (∑ a ∈ event, Real.rpow (weight a) tau) /
    ∑ a : A, Real.rpow (weight a) tau

end FactoredStar
