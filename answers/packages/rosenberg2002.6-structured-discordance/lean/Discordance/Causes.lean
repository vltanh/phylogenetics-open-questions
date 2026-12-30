module

public import Discordance.Triplet

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

lemma causes_nonneg {c a b u v s ρ : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 < s) (hk : calibration u v ρ) :
    ∀ i, 0 ≤ causes c a b u v s ρ i := by
  obtain ⟨hv, hl, hu⟩ := (calibration_range _ _ _).mp hk
  simp only [max_le_iff] at hl
  have hρ : 0 ≤ 1-ρ := by linarith
  have hm : 0 ≤ 1-ρ-c*v/(s+c) := by
    have hs' : 0 < s+c := by linarith
    have h : c*v/(s+c) ≤ v := (div_le_iff₀ hs').mpr (by nlinarith)
    linarith
  have hz : 0 ≤ 1-ρ-v := by linarith
  intro i
  fin_cases i <;> simp [causes]
    <;> first | positivity | linarith

lemma causes_total {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {s : ℝ} (hs : 0 < s) (u v ρ : ℝ) :
    ∑ i, causes c a b u v s ρ i = 1-tripletCurve c a b u v s := by
  simp [causes, tripletCurve, Fin.sum_univ_succ]
  field_simp
  ring

/-- `prop:causes` The priority attribution is a probability law on a discordant call. -/
theorem causes_law (c a b u v s ρ : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 < s) (hk : calibration u v ρ)
    (hd : tripletCurve c a b u v s < 1) :
    probLaw (causeLaw c a b u v s ρ) := by
  have hn := sub_pos.mpr hd
  refine ⟨fun i => div_nonneg (causes_nonneg hc ha hb hs hk i) hn.le, ?_⟩
  simp only [causeLaw, div_eq_mul_inv, ← sum_mul, causes_total hc ha hb hs]
  exact mul_inv_cancel₀ hn.ne'

/-- `prop:causes` The terms are the priority events from the first exponential race. -/
theorem causes_split (c a b u v s ρ ν q : ℝ)
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s)
    (hu : u = (1-ρ)/3 + ρ*q) (hv : v = (1-ρ)*ν) :
    causes c a b u v s ρ =
      ![ρ*(1-q),
        a/(s+c+a)*(1-ρ)*(1-(tripletCurve c a b (1/3) ν s - c*ν/(s+(c+a+b)))),
        s/(s+c+a)*(1-ρ)*(2/3)*((2+ν)/3),
        (c+s/3)/(s+c+a)*(1-ρ)*(2*(1-ν)/3)] := by
  rw [hu, hv]
  funext i
  fin_cases i <;> simp [causes, tripletCurve] <;> field_simp <;> ring

end Discordance.Proof
