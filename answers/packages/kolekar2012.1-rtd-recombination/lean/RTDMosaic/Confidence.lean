module

public import RTDMosaic.Calibration

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- `prop:regret` The truth has bounded regret under the spacing and margin conditions. -/
theorem regret_bound (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (hs : Spaced n r z) (h : Advantage c n z γ B)
    (hcost : τ ≤ γ * r) : regret c τ n z ≤ B := by
  obtain ⟨y,hy⟩ := (optimum c τ hτ n).2
  have hm := margin_sum c n z γ B h y
  have hsw : τ * (switches n z).card ≤ τ * (switches n y).card + γ * (mismatches n z y).card := by
    rcases le_total (switches n z).card (switches n y).card with hle|hle
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hτ).trans
        (le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _)))
    · have hx : ((switches n z).card : ℝ) * r ≤
          (mismatches n z y).card + ((switches n y).card : ℝ) * r := by
        exact_mod_cast switch_count_bound n r z y hs
      have hp := mul_le_mul_of_nonneg_right hcost
        (show 0 ≤ ((switches n z).card : ℝ) - (switches n y).card by
          exact sub_nonneg.mpr (Nat.cast_le.mpr hle))
      nlinarith [mul_le_mul_of_nonneg_left hx hγ]
  rw [regret,←hy,objective,objective]
  linarith

omit [Fintype A] [Nonempty A] in
/-- `thm:region` A label mask incurs a charge for each violation. -/
theorem restricted_cost (c : ℕ → A → ℝ) (τ μ : ℝ) (ok : ℕ → A → Bool) (n : ℕ)
    (y : ℕ → A) :
    objective (restricted c μ ok) τ n y = objective c τ n y +
      ((range (n+1)).filter (fun i => ok i (y i) ≠ true)).card * μ := by
  rw [objective,objective,dataCost,dataCost]
  unfold restricted
  rw [sum_add_distrib]
  have he : (∑ i ∈ range (n+1), if ok i (y i) then (0:ℝ) else μ) =
      ((range (n+1)).filter (fun i => ok i (y i) ≠ true)).card * μ := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro i _
    cases ok i (y i) <;> simp
  rw [he]
  ring

/-- `thm:region` A penalized optimum decides feasibility at a given regret threshold. -/
theorem feasible_restrictions (c : ℕ → A → ℝ) (τ μ ε : ℝ) (ok : ℕ → A → Bool)
    (n : ℕ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hμ : ε < μ) :
    (∃ y : ℕ → A, regret c τ n y ≤ ε ∧ ∀ i ≤ n, ok i (y i) = true) ↔
      best (bellman (restricted c μ ok) τ n) ≤ best (bellman c τ n) + ε := by
  constructor
  · rintro ⟨y,hy,ha⟩
    apply le_trans ((optimum _ _ hτ n).1 y)
    have he : (range (n+1)).filter (fun i => ok i (y i) ≠ true) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi
      exact not_not.mpr (ha i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [restricted_cost,he]
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
    rw [regret] at hy
    linarith
  · intro h
    obtain ⟨y,hy⟩ := (optimum (restricted c μ ok) τ hτ n).2
    rw [←hy,restricted_cost] at h
    let t := (range (n+1)).filter (fun i => ok i (y i) ≠ true)
    have hz := (optimum c τ hτ n).1 y
    have hzero : #t = 0 := by
      by_contra hn
      have ht : (1:ℝ) ≤ #t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hsmall := mul_le_mul_of_nonneg_right ht (show 0 ≤ μ by linarith)
      unfold t at hsmall
      linarith
    refine ⟨y,?_,?_⟩
    · unfold t at hzero
      rw [hzero,Nat.cast_zero,zero_mul] at h
      rw [regret]
      linarith
    · intro i hi
      by_contra hn
      have hm : i ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
      rw [card_eq_zero.mp hzero] at hm
      exact notMem_empty _ hm

/-- `thm:region` A calibration threshold and a masked recurrence decide intersection with the region. -/
theorem region_criterion {I : Type*} [Fintype I] [DecidableEq I] (s : I → ℝ)
    (i : I) (k : ℕ) (hk : 0 < k) (hn : k < Fintype.card I)
    (hcal : ∀ j, j ≠ i → 0 ≤ s j) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ∀ (c : ℕ → A → ℝ) (τ μ : ℝ) (ok : ℕ → A → Bool) (n : ℕ),
      0 ≤ τ → ε < μ →
      ((∃ y : ℕ → A, region s i k c τ n y ∧ ∀ t ≤ n, ok t (y t) = true) ↔
        best (bellman (restricted c μ ok) τ n) ≤ best (bellman c τ n) + ε) := by
  obtain ⟨j,hj,hcut⟩ := cutoff_exists s i k hk hn
  refine ⟨s j,hcal j hj,?_⟩
  intro c τ μ ok n hτ hμ
  simp_rw [region,hcut]
  exact feasible_restrictions c τ μ _ ok n hτ (hcal j hj) hμ

end RTDMosaic
