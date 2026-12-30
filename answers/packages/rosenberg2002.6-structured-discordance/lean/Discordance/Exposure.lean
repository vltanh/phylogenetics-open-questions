module

public import Discordance.Transport

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

/-- `thm:ratio` Adjacent exposure probabilities have geometrically decaying differences. -/
theorem exposure_increment (A B C ρ z z₀ : ℝ) (j : ℕ) :
    exposed A B C ρ z z₀ (j+1) - exposed A B C ρ z z₀ j =
      (1 - ρ) * z₀ * z ^ j * (1 - z) * (B - A) := by
  unfold exposed
  rw [pow_succ]
  ring

/-- `thm:ratio` A nonzero concordance increment identifies one-step survival. -/
theorem three_exposure_decay (A B C ρ z z₀ : ℝ)
    (hcontrast : (1 - ρ) * z₀ * (1 - z) * (B-A) ≠ 0) :
    (exposed A B C ρ z z₀ 2 - exposed A B C ρ z z₀ 1) /
      (exposed A B C ρ z z₀ 1 - exposed A B C ρ z z₀ 0) = z := by
  have h₀ : exposed A B C ρ z z₀ 1 - exposed A B C ρ z z₀ 0 =
      (1 - ρ) * z₀ * (1 - z) * (B - A) := by
    simpa using exposure_increment A B C ρ z z₀ 0
  rw [h₀, exposure_increment A B C ρ z z₀ 1, div_eq_iff hcontrast]
  ring

/-- `thm:ratio` The observed increment ratio recovers a positive exponential hazard. -/
theorem recover_hazard (A B C ρ κ s Δ : ℝ)
    (h : A ≠ B) (hρ : ρ < 1) (hκ : 0 < κ) (hΔ : 0 < Δ) :
    let p := exposed A B C ρ (Real.exp (-κ*Δ)) (Real.exp (-κ*s))
    p 1 ≠ p 0 ∧ -Real.log ((p 2 - p 1)/(p 1 - p 0))/Δ = κ := by
  intro p
  have hz := Real.exp_lt_one_iff.mpr (show -κ*Δ < 0 by nlinarith)
  have hc : (1 - ρ) * Real.exp (-κ*s) * (1 - Real.exp (-κ*Δ)) * (B - A) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_pos.mpr hρ).ne' (Real.exp_pos _).ne')
      (sub_pos.mpr hz).ne') (sub_ne_zero.mpr (Ne.symm h))
  split_ands
  · apply sub_ne_zero.mp
    simpa [p, exposure_increment] using hc
  · dsimp [p]
    rw [three_exposure_decay _ _ _ _ _ _ hc, Real.log_exp]
    field_simp

/-- `prop:alias` Compensated misassignment preserves both one-step exposure laws. -/
theorem two_exposure_alias (A B C ρ z newZ : ℝ) (hz : newZ ≠ 1)
    (newρ : ℝ) (hρ : newρ = 1 - (1 - ρ) * (1 - z) / (1 - newZ))
    (hnz : newρ ≠ 0) (newC : ℝ)
    (hc : newC = (exposed A B C ρ z 1 0 - (1 - newρ) * A) / newρ) :
    ∀ j : Fin 2,
      exposed A B C ρ z 1 j.val = exposed A B newC newρ newZ 1 j.val := by
  have hprod : (1 - newρ) * (1 - newZ) = (1 - ρ) * (1 - z) := by
    rw [hρ, sub_sub_cancel]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hz))
  have hc' : newρ * newC = exposed A B C ρ z 1 0 - (1 - newρ) * A := by
    rw [hc, mul_div_cancel₀ _ hnz]
  have h₀ : exposed A B C ρ z 1 0 = exposed A B newC newρ newZ 1 0 := by
    conv_rhs => unfold exposed
    rw [hc']
    simp
  intro j
  fin_cases j
  · exact h₀
  · have hu := exposure_increment A B C ρ z 1 0
    have hv := exposure_increment A B newC newρ newZ 1 0
    simp only [pow_zero, mul_one, hprod] at hu hv
    change exposed A B C ρ z 1 (0 + 1) = exposed A B newC newρ newZ 1 (0 + 1)
    linarith

/-- `prop:alias` Every faster positive hazard has an alias at exposures zero and one. -/
theorem two_exposure_law {T : Type*} [Fintype T] (a b c : T → ℝ)
    (ha : probLaw a) (hc : probLaw c)
    {ρ z z' : ℝ} (hr : 0 ≤ ρ ∧ ρ < 1) (hz : z < 1) (hf : z' < z) :
    ∃ ρ' c', ρ < ρ' ∧ ρ' < 1 ∧ probLaw c' ∧
      ∀ i : T, ∀ j : Fin 2,
        exposed (a i) (b i) (c i) ρ z 1 j.val = exposed (a i) (b i) (c' i) ρ' z' 1 j.val := by
  let α := (1 - ρ) * (1 - z) / (1 - z')
  let r := 1 - α
  have hx := sub_pos.mpr (hf.trans hz)
  have hα := div_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hz)) hx
  have hα' : α < 1 - ρ := (div_lt_iff₀ hx).mpr
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hf 1) (sub_pos.mpr hr.2))
  have h' : ρ < r := by dsimp [r]; linarith
  have hpos := hr.1.trans_lt h'
  let f := fun i => (r - ρ) * a i + ρ * c i
  have h₀ (i) : 0 ≤ f i := add_nonneg (mul_nonneg (sub_nonneg.mpr h'.le) (ha.1 i))
    (mul_nonneg hr.1 (hc.1 i))
  have h₁ : ∑ i, f i = r := by
    simp only [f, sum_add_distrib, ← mul_sum, ha.2, hc.2]
    ring
  obtain ⟨c', hc', he⟩ := normalize_mass f a h₀ ha h₁
  refine ⟨r, c', h', sub_lt_self _ hα, hc', fun i =>
    two_exposure_alias _ _ _ _ _ _ (hf.trans hz).ne _ rfl hpos.ne' _ ?_⟩
  rw [eq_div_iff hpos.ne', mul_comm, he]
  dsimp [exposed, f]
  ring

/-- `prop:errors` Perturbing the three probabilities gives a deterministic ratio enclosure. -/
theorem positive_exposure_ratio_interval {d₁ d₂ h x y : ℝ}
    (h₀ : 0 ≤ h) (hd : 2*h < d₁)
    (hx : |x-d₁| ≤ 2*h) (hy : |y-d₂| ≤ 2*h) (hypos : 0 ≤ y) :
    (d₂-2*h)/(d₁+2*h) ≤ y/x ∧ y/x ≤ (d₂+2*h)/(d₁-2*h) := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have he : 0 ≤ 2*h := mul_nonneg zero_le_two h₀
  have gx : 0 < d₁ + 2*h := add_pos_of_pos_of_nonneg (he.trans_lt hd) he
  have hdx : 0 < d₁ - 2*h := sub_pos.mpr hd
  have hxl : d₁ - 2*h ≤ x := by linarith
  have hxu : x ≤ d₁ + 2*h := by linarith
  have hyl : d₂ - 2*h ≤ y := by linarith
  have hyu : y ≤ d₂ + 2*h := by linarith
  have hxp : 0 < x := hdx.trans_le hxl
  constructor
  · rcases le_total (d₂ - 2*h) 0 with h | h
    · exact (div_nonpos_of_nonpos_of_nonneg h gx.le).trans (div_nonneg hypos hxp.le)
    · exact div_le_div₀ hypos hyl hxp hxu
  · exact div_le_div₀ (hypos.trans hyu) hyu hdx hxl

end Discordance.Proof
