module

public import RTDMosaic.Alignment

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A]

theorem switches_equal_of_no_errors (n : ℕ) (z y : ℕ → A)
    (h : (mismatches n z y).card = 0) : switches n z = switches n y := by
  apply switches_congr
  intro i hi
  by_contra hn
  have hu : i ∈ mismatches n z y := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  rw [card_eq_zero.mp h] at hu
  exact notMem_empty _ hu

theorem match_counts (n r : ℕ) (z y : ℕ → A) (γ B τ : ℝ) (hγ : 0 < γ)
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hs : Spaced n r z)
    (h : γ * (mismatches n z y).card + τ * (switches n y).card ≤ B + τ * (switches n z).card)
    (h₁ : B < γ + τ) (h₂ : B + τ < γ * r) :
    (switches n y).card = (switches n z).card ∧ γ * (mismatches n z y).card ≤ B ∧
    (mismatches n z y).card < r := by
  have hc : (switches n y).card = (switches n z).card := by
    rcases lt_trichotomy (switches n y).card (switches n z).card with hlt|he|hgt
    · have hstep : ((switches n y).card : ℝ) + 1 ≤ (switches n z).card := by
        exact_mod_cast hlt
      have hx : ((switches n z).card : ℝ) * r ≤
          (mismatches n z y).card + ((switches n y).card : ℝ) * r := by
        exact_mod_cast switch_count_bound n r z y hs
      have hp : γ * r - τ ≤ (γ * r - τ) * (((switches n z).card : ℝ) - (switches n y).card) :=
        le_mul_of_one_le_right (by linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hx hγ.le]
    · exact he
    · have hstep : ((switches n z).card : ℝ) + 1 ≤ (switches n y).card := by
        exact_mod_cast hgt
      have hm : (mismatches n z y).card ≠ 0 := by
        intro hm
        rw [switches_equal_of_no_errors n z y hm] at hgt
        exact lt_irrefl _ hgt
      have ha : 1 ≤ ((mismatches n z y).card : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      linarith [mul_le_mul_of_nonneg_left hstep hτ, mul_le_mul_of_nonneg_left ha hγ.le]
  rw [hc] at h
  have he : γ * (mismatches n z y).card ≤ B := by linarith
  refine ⟨hc,he,?_⟩
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left (show γ * (mismatches n z y).card < γ * r by
    linarith) hγ.le)

variable [Fintype A] [Nonempty A]

/-- `thm:stable` A separated history has a gain bound proportional to its switch count. -/
theorem gain_spaced (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (hs : Spaced n r z) (h : Advantage c n z γ B) :
    (γ * r - τ) * (switches n z).card - B ≤ gain c τ n := by
  have hm : ∀ a : A, (switches n z).card * r ≤ (mismatches n z (fun _ => a)).card := by
    intro a
    simpa [switches] using switch_count_bound n r z (fun _ => a) hs
  have hl := gain_lower c τ hτ n z γ B hγ h _ hm
  rw [Nat.cast_mul] at hl
  linarith

/-- `thm:stable` A near optimum has the correct switch count and a total displacement bound. -/
theorem stable_fit (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B ε : ℝ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hs : Spaced n r z) (h : Advantage c n z γ B)
    (h₁ : B + ε < γ + τ) (h₂ : B + ε + τ < γ * r)
    (y : ℕ → A) (hfit : objective c τ n y ≤ best (bellman c τ n) + ε) :
    (switches n y).card = (switches n z).card ∧ γ * (mismatches n z y).card ≤ B + ε ∧
    Aligned n z y (mismatches n z y).card := by
  have hB : 0 ≤ B := by
    obtain ⟨δ,hn,hB,_⟩ := h
    exact le_trans (sum_nonneg (fun i hi => hn i (Nat.le_of_lt_succ (mem_range.mp hi)))) hB
  have hcost := (optimum c τ hτ n).1 z
  unfold objective at hfit hcost
  obtain ⟨hc,he,hl⟩ := match_counts n r z y γ (B+ε) τ hγ (add_nonneg hB hε)
    hτ hs (by linarith [margin_sum c n z γ B h y]) h₁ h₂
  exact ⟨hc,he,locate n r z y (long_of_spaced hs) hl hc.le⟩

end RTDMosaic
