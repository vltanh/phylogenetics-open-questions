module
public import LabelledColless.Main
public noncomputable section
namespace LabelledCollessChallenge
open LabelledColless Filter Topology
open scoped BigOperators

theorem labelledRoot (n : ℕ) (h : 2 ≤ n) : planeCount n =
    ∑ a ∈ Finset.Ico 1 n, if splitOK n a then planeCount a * planeCount (n-a) else 0 := by
  apply LabelledColless.labelledRoot <;> assumption

theorem planeLabelTransport (n : ℕ) (hn : 0 < n) :
    2^(n-1) * labelCount n = n.factorial * planeCount n ∧
      ∀ d, 2^(n-1) * labelBand n d = n.factorial * planeBand n d := by
  apply LabelledColless.planeLabelTransport <;> assumption

theorem uniquePolynomials : ∃! P : ℕ → BPoly, goodPolys P := by
  apply LabelledColless.uniquePolynomials <;> assumption

theorem planeSpectrum (P : ℕ → BPoly) (hp : goodPolys P) (s h d : ℕ) :
    (P s).natDegree ≤ s ∧
      coefAt (P s) (2^h) d =
        if s ≤ 2^h then (planeBand (2^h+s) d : ℚ) else 0 := by
  apply LabelledColless.planeSpectrum <;> assumption

theorem optimumFormula (P : ℕ → BPoly) (hp : goodPolys P) (h s : ℕ) (hs : s ≤ 2^h) :
    (labelCount (2^h+s) : ℚ) =
      ((2^h+s).factorial : ℚ) * coefAt (P s) (2^h) 0 / 2^(2^h+s-1) := by
  apply LabelledColless.optimumFormula <;> assumption

theorem reflection (h s d : ℕ) (hs : s ≤ 2^h) :
    planeBand (2^h+s) d = planeBand (2^(h+1)-s) d := by
  apply LabelledColless.reflection <;> assumption

theorem densityDistribution (P : ℕ → BPoly) (hp : goodPolys P) (s : ℕ) (hs : 0 < s) :
    (∀ d, 0 ≤ density P s d ∧ (bitsum s < d → density P s d = 0)) ∧
      (∑ d ∈ Finset.range (bitsum s+1), density P s d) = 1 ∧
      0 < density P s 0 ∧ (density P s 0 = 1 ↔ s ≤ 3) := by
  apply LabelledColless.densityDistribution <;> assumption

theorem approximation (P : ℕ → BPoly) (hp : goodPolys P) (h s : ℕ)
    (hs : 0 < s) (fits : s ≤ 2^h) :
    tv P h s ≤ 1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ∧
      1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ≤ (s.choose 2 : ℚ)/2^h := by
  apply LabelledColless.approximation <;> assumption

theorem offsetFour (P : ℕ → BPoly) (hp : goodPolys P) (h : ℕ) (fits : 2 ≤ h) :
    density P 4 0 = 3/7 ∧ finiteMass h 4 0 = 3/7 + 4/(7*((2:ℚ)^h-3)) := by
  apply LabelledColless.offsetFour <;> assumption
end LabelledCollessChallenge
