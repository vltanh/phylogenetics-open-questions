module

public import OptimalQuartetRates.Height

@[expose] public noncomputable section

namespace OptimalQuartetRates

open Real Set

theorem rateDenominator_hasDerivAt (τ r : ℝ) (hr : 0 < r) :
    HasDerivAt (rateDenominator τ)
      (4 * heightTerm τ r * deriv (heightTerm τ) r -
        (4 / (r^2 * (3+r)) + 4 / (r * (3+r)^2))) r := by
  have a := (heightTerm_hasDerivAt τ r hr).differentiableAt.hasDerivAt
  have h := hasDerivAt_id' r
  have b : r * (3+r) ≠ 0 := by positivity
  unfold rateDenominator
  convert ((a.pow 2).const_mul 2).add ((hasDerivAt_const r (4 : ℝ)).div
    (h.mul (h.const_add 3)) b) using 1
  dsimp
  field_simp
  ring

theorem rateDenominator_continuous (τ : ℝ) :
    ContinuousOn (rateDenominator τ) (Ioi 0) := by
  exact fun r hr => (rateDenominator_hasDerivAt τ r hr).continuousAt.continuousWithinAt

theorem rateDenominator_deriv_strictMono (τ : ℝ) (hτ : 0 < τ) :
    StrictMonoOn (deriv (rateDenominator τ)) (Ioi 0) := by
  intro r hr s hs lt
  have rp : 0 < r := hr
  have sp : 0 < s := hs
  have h := heightTerm_strictMono τ hτ hr hs lt
  have d := heightTerm_deriv_strictMono τ hτ hr hs lt
  have pos := heightTerm_pos τ r hτ rp
  have dp := heightTerm_deriv_pos τ r hτ rp
  rw [(rateDenominator_hasDerivAt τ r rp).deriv, (rateDenominator_hasDerivAt τ s sp).deriv]
  gcongr

theorem rateDenominator_deriv_increases (τ σ r : ℝ) (hτ : 0 < τ)
    (lt : τ < σ) (hr : 0 < r) :
    deriv (rateDenominator τ) r < deriv (rateDenominator σ) r := by
  obtain ⟨h,d⟩ := heightTerm_increases r τ σ hr hτ lt
  have pos := heightTerm_pos τ r hτ hr
  have dp := heightTerm_deriv_pos τ r hτ hr
  rw [(rateDenominator_hasDerivAt τ r hr).deriv, (rateDenominator_hasDerivAt σ r hr).deriv]
  gcongr

theorem rateDenominator_convex (τ : ℝ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Ioi 0) (rateDenominator τ) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) (rateDenominator_continuous τ) ?_
  exact (rateDenominator_deriv_strictMono τ hτ).mono interior_subset

theorem rateDenominator_small (τ r : ℝ) (hr : 0 < r) (small : r ≤ 1) :
    1 / r ≤ rateDenominator τ r := by
  have h : 1 / r ≤ 4 / (r * (3+r)) := by
    apply (div_le_div_iff₀ hr (by positivity)).mpr
    nlinarith
  exact h.trans (le_add_of_nonneg_left (by positivity))

theorem rateDenominator_large (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    τ*r ≤ rateDenominator τ r := by
  have h := exp_le_heightTerm τ r hτ hr
  have a := Real.add_one_le_exp (τ*r)
  have p := mul_pos hτ hr
  refine le_trans (b := 2 * heightTerm τ r ^ 2) ?_ (le_add_of_nonneg_right (by positivity))
  nlinarith [sq_nonneg (heightTerm τ r - 1)]

theorem rateDenominator_stationary (τ r : ℝ) (best : Maximizes (coefficient τ) r) :
    deriv (rateDenominator τ) r = 0 := by
  have h : IsMinOn (rateDenominator τ) (Ioi 0) r := by
    intro s hs
    exact le_of_one_div_le_one_div (rateDenominator_pos τ s hs) (best.2 s hs)
  exact (h.isLocalMin (Ioi_mem_nhds best.1)).deriv_eq_zero

theorem coefficient_maximizer (τ : ℝ) (hτ : 0 < τ) :
    ∃ r, Maximizes (coefficient τ) r := by
  let m := rateDenominator τ 1
  have pos : 0 < m := rateDenominator_pos τ 1 zero_lt_one
  have m1 : 1 ≤ m := by simpa [m] using rateDenominator_small τ 1 zero_lt_one le_rfl
  let a := 1 / m
  let b := 1 + m / τ
  have ap : 0 < a := one_div_pos.mpr pos
  have a1 : a ≤ 1 := by simpa [a] using one_div_le_one_div_of_le zero_lt_one m1
  have b1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have mid : (1 : ℝ) ∈ Icc a b := ⟨a1,b1⟩
  have sub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hr => ap.trans_le hr.1
  obtain ⟨r, rin, minimum⟩ := isCompact_Icc.exists_isMinOn ⟨1, mid⟩
    ((rateDenominator_continuous τ).mono sub)
  have rp : 0 < r := sub rin
  refine ⟨r, rp, ?_⟩
  intro s hs
  apply one_div_le_one_div_of_le (rateDenominator_pos τ r rp)
  by_cases inside : s ∈ Icc a b
  · exact minimum inside
  apply le_trans (minimum mid)
  change m ≤ rateDenominator τ s
  rcases lt_or_ge s a with small | lower
  · have h : s * m ≤ 1 := (lt_div_iff₀ pos).mp small |>.le
    exact ((le_div_iff₀' hs).mpr h).trans (rateDenominator_small τ s hs (small.le.trans a1))
  · have large : b < s := lt_of_not_ge (fun h => inside ⟨lower,h⟩)
    have h : m / τ ≤ s := le_trans (le_add_of_nonneg_left zero_le_one) large.le
    exact ((div_le_iff₀' hτ).mp h).trans (rateDenominator_large τ s hτ hs)

theorem unique_short_edge_optimum (τ : ℝ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Set.Ioi 0) (rateDenominator τ) ∧
      ∃! r, Maximizes (coefficient τ) r := by
  obtain ⟨r, hr⟩ := coefficient_maximizer τ hτ
  refine ⟨rateDenominator_convex τ hτ, r, hr, ?_⟩
  intro s hs
  exact (rateDenominator_deriv_strictMono τ hτ).injOn hs.1 hr.1
    ((rateDenominator_stationary τ s hs).trans (rateDenominator_stationary τ r hr).symm)

theorem optima_decrease (τ₁ τ₂ r₁ r₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (h₁ : Maximizes (coefficient τ₁) r₁)
    (h₂ : Maximizes (coefficient τ₂) r₂) :
    r₂ < r₁ := by
  by_contra! le
  have lt := rateDenominator_deriv_increases τ₁ τ₂ r₁ hτ₁ hτ h₁.1
  have mono := (rateDenominator_deriv_strictMono τ₂ (hτ₁.trans hτ)).monotoneOn h₁.1 h₂.1 le
  have bad := lt.trans_le mono
  rw [rateDenominator_stationary τ₁ r₁ h₁, rateDenominator_stationary τ₂ r₂ h₂] at bad
  exact lt_irrefl _ bad

theorem coefficient_unimodal (τ r : ℝ) (hτ : 0 < τ) (best : Maximizes (coefficient τ) r) :
    StrictMonoOn (coefficient τ) (Ioc 0 r) ∧ StrictAntiOn (coefficient τ) (Ici r) := by
  have left : Ioc 0 r ⊆ Ioi (0 : ℝ) := fun _ h => h.1
  have right : Ici r ⊆ Ioi (0 : ℝ) := fun _ h => best.1.trans_le h
  have zero := rateDenominator_stationary τ r best
  have inc := rateDenominator_deriv_strictMono τ hτ
  have lo : StrictAntiOn (rateDenominator τ) (Ioc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      ((rateDenominator_continuous τ).mono left) ?_
    rw [interior_Ioc]
    intro s hs
    exact (inc hs.1 best.1 hs.2).trans_eq zero
  have hi : StrictMonoOn (rateDenominator τ) (Ici r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      ((rateDenominator_continuous τ).mono right) ?_
    rw [interior_Ici]
    intro s hs
    exact zero.symm.trans_lt (inc best.1 (best.1.trans hs) hs)
  exact ⟨fun _ hx _ hy lt =>
    one_div_lt_one_div_of_lt (rateDenominator_pos τ _ (left hy)) (lo hx hy lt),
    fun _ hx _ hy lt =>
      one_div_lt_one_div_of_lt (rateDenominator_pos τ _ (right hx)) (hi hx hy lt)⟩

theorem optimal_value_decreases (τ₁ τ₂ r₁ r₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (h₁ : Maximizes (coefficient τ₁) r₁)
    (h₂ : Maximizes (coefficient τ₂) r₂) :
    coefficient τ₂ r₂ < coefficient τ₁ r₁ := by
  have pos := heightTerm_pos τ₁ r₂ hτ₁ h₂.1
  have h := (heightTerm_increases r₂ τ₁ τ₂ h₂.1 hτ₁ hτ).1
  apply lt_of_lt_of_le _ (h₁.2 r₂ h₂.1)
  apply one_div_lt_one_div_of_lt (rateDenominator_pos τ₁ r₂ h₂.1)
  unfold rateDenominator
  gcongr

end OptimalQuartetRates
