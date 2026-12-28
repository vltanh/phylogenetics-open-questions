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


open scoped Topology
theorem exit_mass_counts (T : Locus) (h : admissible T) (k : ℕ) :
    exitMass T k = ((genealogyExit T).map fun (forest, p) =>
      if forest.length = k then p else 0).sum := by
  sorry

theorem daughter_count_certificate (a b : Locus)
    (ha : admissible a) (hb : admissible b) :
    0 < daughterMass a b ∧ (0 ≤ mismatch a b) ∧
    mismatch a b ≤ failureBound a b ∧
    failureBound a b ≤ 1 - completeMass a * completeMass b ∧
    1 - completeMass a * completeMass b ≤ exposure a + exposure b := by
  sorry

theorem truncated_exponential_bound (S : ℝ → ℝ) (ν length t : ℝ)
    (hν : 0 < ν) (ht : 0 ≤ t) (hlt : t ≤ length)
    (hmono : S length ≤ S t) (hS : 0 ≤ S length)
    (hlen : S length < 1) (htail : S t ≤ Real.exp (-t / ν)) :
    (S t - S length) / (1 - S length) ≤ Real.exp (-t / ν) := by
  sorry

theorem coupled_alignment_bound {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSingletonClass Y] (X X' : Ω → Y) (A : Set Ω)
    (hX : Measurable X) (hX' : Measurable X') (hA : MeasurableSet A)
    (K m : ℕ) (q r ν : ℝ)
    (coupled : (P {w | w ∈ A ∧ X w ≠ X' w}).toReal ≤
      K * q * r * ((3 * m - 4 : ℕ) : ℝ) * ν) :
    measurableTV (Measure.map X P) (Measure.map X' P) ≤
      defect P A + K * q * r * ((3 * m - 4 : ℕ) : ℝ) * ν := by
  sorry

theorem integrated_discount_bound (data : BirthDeathExposure)
    (ν : ℝ) (hν : 0 < ν)
    (fixed randomFixed randomRandom : ℝ)
    (hfixed : fixed ≤ data.countBound * Real.exp (-data.g / ν))
    (hmixed : randomFixed ≤ 6 * ν * data.copyBound * data.fixedDates.card)
    (hrandom : randomRandom ≤ data.pairBound * ν) :
    fixed + randomFixed + randomRandom ≤
      data.countBound * Real.exp (-data.g / ν) +
        (6 * data.copyBound * data.fixedDates.card + data.pairBound) * ν := by
  sorry

theorem short_mother_exact (z : ℚ) (hz : 0 < z) (hz₁ : z < 1) :
    mismatch (.branch z false (.tip 0) (.tip 1)) (.tip 2) = (2 / 3) * z := by
  sorry

theorem short_mother_integrated_lower (f : ℝ → ℝ) (ν c : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hb : ∀ s ∈ Set.Ioo 0 ν, c ≤ f s)
    (hi : IntervalIntegrable (fun s => (2/3) * f s * Real.exp (-s/ν)) volume 0 ν) :
    (2 / 3) * c * (1 - Real.exp (-1)) * ν ≤
      ∫ s in 0..ν, (2 / 3) * f s * Real.exp (-s/ν) := by
  sorry


noncomputable def variationL1 {Ω : Type} [MeasurableSpace Ω]
    (μ ν : Measure Ω) : ℝ :=
  sSup {x : ℝ | ∃ f : Ω → ℝ, Measurable f ∧ (∀ w, |f w| ≤ 1) ∧
    x = |(∫ w, f w ∂μ) - ∫ w, f w ∂ν|}

theorem expected_posterior_error {Y X : Type}
    [Fintype Y] [MeasurableSpace X]
    (p q : Y → ℝ) (P Q : Y → Measure X)
    (hP : ∀ y, IsProbabilityMeasure (P y)) (hQ : ∀ y, IsProbabilityMeasure (Q y))
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (ε : ℝ)
    (hjoint : (∑ y, variationL1
      (ENNReal.ofReal (p y) • P y) (ENNReal.ofReal (q y) • Q y)) ≤ 2 * ε)
    (hmarg : (∑ y, |p y - q y|) ≤ 2 * ε) :
    (∑ y, p y * measurableTV (P y) (Q y)) ≤ 2 * ε := by
  sorry

end DLCoalApproxChallenge
