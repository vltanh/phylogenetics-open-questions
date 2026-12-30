module

public import Discordance.TripletDefs
public import Discordance.Clock

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

lemma pair_nonneg {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ i j, 0 ≤ pairRates c a b i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pairRates] <;> linarith

/-- `thm:triplet` Solving the switching and coalescence equations gives the rational curve. -/
theorem triplet_frequency (c a b u v s : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 < s) :
    clockValue (pairRates c a b) s (pairCalls u v) 0 = tripletCurve c a b u v s ∧
    clockValue (pairRates c a b) s (pairCalls u v) 1 =
      tripletCurve c a b u v s - c*v/(s+(c+a+b)) := by
  let r := tripletCurve c a b u v s
  let f : Fin 4 → ℝ := ![r,r-c*v/(s+(c+a+b)),u+2*v/3,u-v/3]
  have h : f = clockValue (pairRates c a b) s (pairCalls u v) := by
    rw [← clock_equation _ (pair_nonneg hc ha hb) s hs]
    funext i
    fin_cases i <;> simp [clockMap, drift, pairRates, pairCalls, Fin.sum_univ_succ, f, r,
      tripletCurve] <;> field_simp <;> ring
  rw [← h]
  exact ⟨rfl, rfl⟩

/-- `thm:calibration` Admissible contamination probabilities form an explicit interval. -/
theorem calibration_range (u v ρ : ℝ) :
    calibration u v ρ ↔
      0 ≤ v ∧ max 0 (max (1-3*u) ((3*u-1)/2)) ≤ ρ ∧ ρ ≤ 1-v := by
  simp only [calibration, max_le_iff]
  constructor
  · rintro ⟨hρ, hu, ν, q, ⟨hn, hv⟩, ⟨hq, ht⟩, rfl, rfl⟩
    have h₁ := mul_nonneg (sub_nonneg.mpr hu) hn
    have h₂ := mul_le_of_le_one_right (sub_nonneg.mpr hu) hv
    have h₃ := mul_nonneg hρ hq
    have h₄ := mul_le_of_le_one_right hρ ht
    exact ⟨h₁, ⟨hρ, by constructor <;> linarith⟩, by linarith⟩
  · rintro ⟨hv, ⟨hρ, h₁, h₂⟩, h₃⟩
    refine ⟨hρ, by linarith, v/(1-ρ), (u-(1-ρ)/3)/ρ, ?_, ?_, ?_, ?_⟩
    · rcases (show 0 ≤ 1-ρ by linarith).eq_or_lt with h | h
      · simp [← h]
      exact ⟨div_nonneg hv h.le, (div_le_iff₀ h).mpr (by linarith)⟩
    · rcases hρ.eq_or_lt with h | h
      · simp [← h]
      exact ⟨div_nonneg (by linarith) h.le, (div_le_iff₀ h).mpr (by linarith)⟩
    · rcases hρ.eq_or_lt with h | h
      · rw [← h, zero_mul]
        linarith
      rw [mul_div_cancel₀ _ h.ne']
      ring
    · by_cases h : 1 - ρ = 0
      · rw [h, zero_mul]
        linarith
      rw [mul_div_cancel₀ _ h]

end Discordance.Proof
