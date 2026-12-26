module

public import LabelledColless.Main

@[expose] public noncomputable section

namespace LabelledCollessChallenge
open LabelledColless Polynomial Finset

theorem uniquePolynomials : ∃! P : ℕ → BPoly, goodPolys P :=
  LabelledColless.uniquePolynomials

theorem offset_degree (P : ℕ → BPoly) (good : goodPolys P) (s : ℕ) :
    (P s).natDegree ≤ s :=
  LabelledColless.offset_degree P good s

theorem slotSpectrum_eval (P : ℕ → BPoly) (good : goodPolys P) (s h : ℕ) :
    specAt (P s) (2^h) = slotSpectrum h s :=
  LabelledColless.slotSpectrum_eval P good s h

theorem slotSpectrum_outside (h s : ℕ) (hs : 2^h < s) : slotSpectrum h s = 0 :=
  LabelledColless.slotSpectrum_outside h s hs

theorem collision_bound (x s : ℕ) (hx : 0 < x) (hs : s ≤ x) :
    1 - (x.descFactorial s : ℚ)/(x : ℚ)^s ≤ (s.choose 2 : ℚ)/(x : ℚ) :=
  LabelledColless.collision_bound x s hx hs

theorem variation_bound (D : Finset ℕ) (p q mix : ℕ → ℚ) (w : ℚ)
    (hw : w ≤ 1) (hp : ∀ d ∈ D, 0 ≤ p d) (hq : ∀ d ∈ D, 0 ≤ q d)
    (totalP : ∑ d ∈ D, p d = 1) (totalQ : ∑ d ∈ D, q d = 1)
    (hm : ∀ d ∈ D, mix d = w * p d + (1-w) * q d) :
    (∑ d ∈ D, |p d - mix d|)/2 ≤ 1-w :=
  LabelledColless.variation_bound D p q mix w hw hp hq totalP totalQ hm

theorem approximation (P : ℕ → BPoly) (h s : ℕ) (fits : s ≤ 2^h)
    (collision : ℕ → ℚ)
    (collision_nonneg : ∀ d ∈ Finset.range (bitsum s+1), 0 ≤ collision d)
    (finite_total : ∑ d ∈ Finset.range (bitsum s+1), finiteMass h s d = 1)
    (collision_total : ∑ d ∈ Finset.range (bitsum s+1), collision d = 1)
    (mix : ∀ d ∈ Finset.range (bitsum s+1), density P s d =
      (((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s) * finiteMass h s d +
      (1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s) * collision d) :
    tv P h s ≤ 1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ∧
      1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ≤ (s.choose 2 : ℚ)/2^h :=
  LabelledColless.approximation P h s fits collision collision_nonneg finite_total collision_total mix

theorem offsetFour_count (h : ℕ) :
    (slotSpectrum h 4).coeff 0 = (2 : ℚ)^h * ((2 : ℚ)^h-1) * ((2 : ℚ)^h-2) * (3*(2 : ℚ)^h-5)/168 :=
  LabelledColless.offsetFour_count h

theorem offsetFour (P : ℕ → BPoly) (good : goodPolys P) (h : ℕ) (fits : 2 ≤ h)
    (band : (planeBand (2^h+4) 0 : ℚ) = (slotSpectrum h 4).coeff 0) :
    density P 4 0 = 3/7 ∧ finiteMass h 4 0 = 3/7 + 4/(7*((2:ℚ)^h-3)) :=
  LabelledColless.offsetFour P good h fits band

end LabelledCollessChallenge
