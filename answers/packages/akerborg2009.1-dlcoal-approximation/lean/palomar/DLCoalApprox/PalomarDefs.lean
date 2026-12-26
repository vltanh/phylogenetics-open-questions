import Mathlib

open scoped BigOperators
open MeasureTheory Filter

namespace DLCoalApproxChallenge

inductive Locus where
  | tip (label : ℕ)
  | branch (z : ℚ) (daughter : Bool) (left right : Locus)
  deriving DecidableEq

def leaves : Locus → ℕ
  | .tip _ => 1
  | .branch _ _ a b => leaves a + leaves b

def admissible : Locus → Prop
  | .tip _ => True
  | .branch z _ a b => 0 < z ∧ z < 1 ∧ admissible a ∧ admissible b

def rate (j : ℕ) : ℚ := (Nat.choose j 2 : ℚ)

def coefficients (m : ℕ) : ℕ → (ℕ → ℚ)
  | 0 => fun j => if j = m then 1 else 0
  | t + 1 =>
    let k := m - (t + 1)
    let prior := coefficients m t
    let c := fun j => rate (k + 1) * prior j / (rate j - rate k)
    fun j => if j = k then ∑ u ∈ Finset.Icc (k + 1) m, c u
      else if k < j ∧ j ≤ m then -c j else 0

def countKernel (z : ℚ) (m k : ℕ) : ℚ :=
  if k = 0 ∨ m < k then 0 else
    ∑ j ∈ Finset.Icc k m, coefficients m (m - k) j * z^(Nat.choose j 2)

def entryMass (leftN rightN : ℕ) (left right : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 leftN, if i < k ∧ k - i ≤ rightN then left i * right (k - i) else 0

def exitMass : Locus → ℕ → ℚ
  | .tip _, j => if j = 1 then 1 else 0
  | .branch z daughter left right, j => if daughter ∧ j ≠ 1 then 0 else
    ∑ k ∈ Finset.Icc 1 (leaves left + leaves right),
      entryMass (leaves left) (leaves right) (exitMass left) (exitMass right) k *
        countKernel z k j

def daughterMass (left right : Locus) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (leaves left + leaves right),
    entryMass (leaves left) (leaves right) (exitMass left) (exitMass right) k

def completeMass : Locus → ℚ
  | .tip _ => 1
  | .branch z _ a b => (1 - z) * completeMass a * completeMass b

def exposure : Locus → ℚ
  | .tip _ => 0
  | .branch z _ a b => z + exposure a + exposure b

noncomputable def failureBound (left right : Locus) : ℚ :=
  1 - completeMass left * completeMass right / daughterMass left right

inductive Gene where
  | tip (label : ℕ)
  | join (a b : Gene)
  deriving DecidableEq

def mergeAt (forest : List Gene) (i j : ℕ) : List Gene :=
  match forest[i]?, forest[j]? with
  | some a, some b => .join a b :: (forest.eraseIdx j).eraseIdx i
  | _, _ => forest

def weightedMerger (forest : List Gene) (mass : ℚ) : List (List Gene × ℚ) :=
  (List.range forest.length).flatMap fun j =>
    (List.range j).map fun i =>
      (mergeAt forest i j, mass / (Nat.choose forest.length 2 : ℚ))

def applyMergers : ℕ → List (List Gene × ℚ) → List (List Gene × ℚ)
  | 0, xs => xs
  | n + 1, xs => applyMergers n (xs.flatMap fun (forest, p) => weightedMerger forest p)

def genealogyExit : Locus → List (List Gene × ℚ)
  | .tip label => [([.tip label], 1)]
  | .branch z daughter a b =>
    (genealogyExit a).flatMap fun (fa, pa) =>
      (genealogyExit b).flatMap fun (fb, pb) =>
        let forest := fa ++ fb
        (List.range forest.length).flatMap fun j =>
          if daughter ∧ j ≠ 0 then [] else
            applyMergers (forest.length - (j + 1))
              [(forest, pa * pb * countKernel z forest.length (j + 1))]

def geneLaw (a b : Locus) : List (List Gene × ℚ) :=
  (genealogyExit a).flatMap fun (fa, pa) =>
    (genealogyExit b).flatMap fun (fb, pb) =>
      applyMergers ((fa ++ fb).length - 1) [(fa ++ fb, pa * pb)]

def locusTopology : Locus → Gene
  | .tip label => .tip label
  | .branch _ _ a b => .join (locusTopology a) (locusTopology b)

def equivalent : Gene → Gene → Bool
  | .tip a, .tip b => a == b
  | .join a b, .join c d =>
    (equivalent a c && equivalent b d) || (equivalent a d && equivalent b c)
  | _, _ => false

def matchMass (a b : Locus) : ℚ :=
  let target := Gene.join (locusTopology a) (locusTopology b)
  ((geneLaw a b).map fun (trees, mass) =>
    if (trees.head?).any (equivalent target) then mass else 0).sum

def mismatch (a b : Locus) : ℚ := 1 - matchMass a b / daughterMass a b

noncomputable def measurableTV {Ω : Type} [MeasurableSpace Ω]
    (μ ν : Measure Ω) : ℝ :=
  sSup {x : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ x = |(μ A).toReal - (ν A).toReal|}

def defect {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) : ℝ :=
  (μ Aᶜ).toReal

noncomputable def discount (ν : ℝ) (dates : ℝ × ℝ) : ℝ :=
  Real.exp (-|dates.1 - dates.2| / ν)

structure BirthDeathExposure where
  fixedDates : Finset ℝ
  timeHorizon : ℝ
  countBound : ℝ
  copyBound : ℝ
  pairBound : ℝ
  g : ℝ
  countNonnegative : 0 ≤ countBound
  copyNonnegative : 0 ≤ copyBound
  pairNonnegative : 0 ≤ pairBound
  gapPositive : 0 < g

end DLCoalApproxChallenge
