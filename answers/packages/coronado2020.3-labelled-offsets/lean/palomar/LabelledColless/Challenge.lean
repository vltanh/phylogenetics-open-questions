module

public import LabelledColless.Defs

@[expose] public noncomputable section

namespace LabelledCollessChallenge
open LabelledColless Polynomial Finset

theorem uniquePolynomials : ∃! P : ℕ → BPoly, goodPolys P := by
  sorry

theorem offset_degree (P : ℕ → BPoly) (good : goodPolys P) (s : ℕ) :
    (P s).natDegree ≤ s := by
  sorry

theorem slotSpectrum_eval (P : ℕ → BPoly) (good : goodPolys P) (s h : ℕ) :
    specAt (P s) (2^h) = slotSpectrum h s := by
  sorry

theorem slotSpectrum_outside (h s : ℕ) (hs : 2^h < s) : slotSpectrum h s = 0 := by
  sorry

theorem collision_bound (x s : ℕ) (hx : 0 < x) (hs : s ≤ x) :
    1 - (x.descFactorial s : ℚ)/(x : ℚ)^s ≤ (s.choose 2 : ℚ)/(x : ℚ) := by
  sorry

theorem variation_bound (D : Finset ℕ) (p q mix : ℕ → ℚ) (w : ℚ)
    (hw : w ≤ 1) (hp : ∀ d ∈ D, 0 ≤ p d) (hq : ∀ d ∈ D, 0 ≤ q d)
    (totalP : ∑ d ∈ D, p d = 1) (totalQ : ∑ d ∈ D, q d = 1)
    (hm : ∀ d ∈ D, mix d = w * p d + (1-w) * q d) :
    (∑ d ∈ D, |p d - mix d|)/2 ≤ 1-w := by
  sorry

theorem approximation (P : ℕ → BPoly) (h s : ℕ) (fits : s ≤ 2^h)
    (collision : ℕ → ℚ)
    (collision_nonneg : ∀ d ∈ Finset.range (bitsum s+1), 0 ≤ collision d)
    (finite_total : ∑ d ∈ Finset.range (bitsum s+1), finiteMass h s d = 1)
    (collision_total : ∑ d ∈ Finset.range (bitsum s+1), collision d = 1)
    (mix : ∀ d ∈ Finset.range (bitsum s+1), density P s d =
      (((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s) * finiteMass h s d +
      (1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s) * collision d) :
    tv P h s ≤ 1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ∧
      1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ≤ (s.choose 2 : ℚ)/2^h := by
  sorry

theorem offsetFour_count (h : ℕ) :
    (slotSpectrum h 4).coeff 0 = (2 : ℚ)^h * ((2 : ℚ)^h-1) * ((2 : ℚ)^h-2) * (3*(2 : ℚ)^h-5)/168 := by
  sorry

theorem offsetFour (P : ℕ → BPoly) (good : goodPolys P) (h : ℕ) (fits : 2 ≤ h)
    (band : (planeBand (2^h+4) 0 : ℚ) = (slotSpectrum h 4).coeff 0) :
    density P 4 0 = 3/7 ∧ finiteMass h 4 0 = 3/7 + 4/(7*((2:ℚ)^h-3)) := by
  sorry

end LabelledCollessChallenge
