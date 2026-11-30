import DivergingKmers.Main

/-! Convergence follows from the proved finite risk bound.

The explicit budget tends to zero whenever the endpoint length, number of lags,
and usable number of starts all diverge. The second theorem applies the finite
sampling-model theorem at every index and squeezes the actual failure probability.
Neither convergence nor a statistical error estimate is assumed.

Source-reviewed, uncompiled draft.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace DivergingKmers

theorem finite_budget_tendsto_zero (n : ℕ) (ε : ℝ) (h R L : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) (hR : Tendsto R atTop atTop)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun t => (n : ℝ) / (2 : ℝ)^(h t) +
      (n.choose 2 : ℝ) * (3/(R t : ℝ) + 4/(L t : ℝ)) / ε^2) atTop (𝓝 0) := by
  have hp : Tendsto (fun t => (2 : ℝ)^(h t)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp hh
  have hb : Tendsto (fun t => (n : ℝ)/(2 : ℝ)^(h t)) atTop (𝓝 0) :=
    hp.const_div_atTop (n : ℝ)
  have hr : Tendsto (fun t => 3/(R t : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp hR
  have hl : Tendsto (fun t => 4/(L t : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).comp hL
  simpa only [zero_add, mul_zero, zero_div] using
    hb.add (((hr.add hl).const_mul (n.choose 2 : ℝ)).div_const (ε^2))

/-- The lag selector diverges for every diverging endpoint length. -/
theorem selectedR_tendsto_atTop (h : ℕ → ℕ) (hh : Tendsto h atTop atTop) :
    Tendsto (fun m => selectedR m (h m)) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hh b
  refine ⟨max N (2 * b), ?_⟩
  intro m hm
  have hNm : N ≤ m := (le_max_left N (2 * b)).trans hm
  have hbm : 2 * b ≤ m := (le_max_right N (2 * b)).trans hm
  have hbh : b ≤ h m := hN m hNm
  exact le_min hbh (by omega)

/-- At least half the sample remains available, regardless of the endpoint length. -/
theorem selectedL_tendsto_atTop (h : ℕ → ℕ) :
    Tendsto (fun m => selectedL m (h m)) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨2 * b, ?_⟩
  intro m hm
  have hr : selectedR m (h m) ≤ m / 2 := min_le_right _ _
  unfold selectedL
  omega

/-- The paper's displayed budget vanishes for every diverging k sequence;
no logarithmic or polynomial growth rate is imposed. Feasibility k≤m is a
separate finite-model hypothesis, required when applying the statistical bound. -/
theorem riskBudget_tendsto_zero (n : ℕ) (ε : ℝ) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun m => riskBudget n m (k m) ε) atTop (𝓝 0) := by
  have hh : Tendsto (fun m => k m - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hk
  have hr := selectedR_tendsto_atTop (fun m => k m - 1) hh
  have hl := selectedL_tendsto_atTop (fun m => k m - 1)
  simpa only [riskBudget, selectedR, selectedL] using
    finite_budget_tendsto_zero n ε (fun m => k m - 1)
      (fun m => selectedR m (k m - 1)) (fun m => selectedL m (k m - 1)) hh hr hl

/-- Actual simultaneous consistency under the explicit word-marginal model.
The sampling spaces and correlations may vary with the index. -/
theorem simultaneous_consistency {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (n : ℕ) (h R L : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) (hRt : Tendsto R atTop atTop)
    (hLt : Tendsto L atTop atTop)
    (hL : ∀ t, 0 < L t) (hRpos : ∀ t, 0 < R t)
    (hR : ∀ t, R t ≤ h t) (hm : ∀ t, h t < L t + R t)
    (Q : ∀ t, FiniteLaw (Ω t))
    (sample : ∀ t, Fin n → Ω t → Fin (L t + R t) → Bool)
    (ρ : ℕ → PairIndex n → ℝ)
    (hρ0 : ∀ t p, 0 ≤ ρ t p) (hρ1 : ∀ t p, ρ t p ≤ 1)
    (hleaf : ∀ t v, pushLaw (Q t) (sample t v) = uniformWordLaw (L t + R t))
    (hpair : ∀ t p, pushLaw (Q t)
        (jointPair (sample t) lowerEndpoint upperEndpoint p) =
      pairIID (I := Fin (L t + R t)) (ρ t p) (by linarith [hρ0 t p]) (hρ1 t p))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun t => eventMass (Q t)
      (familyFailure (sample t) lowerEndpoint upperEndpoint (ρ t) (hR t) ε))
      atTop (𝓝 0) := by
  classical
  have hnon (t : ℕ) : 0 ≤ eventMass (Q t)
      (familyFailure (sample t) lowerEndpoint upperEndpoint (ρ t) (hR t) ε) := by
    unfold eventMass
    apply Finset.sum_nonneg
    intro ω _
    split_ifs <;> first | exact (Q t).nonnegative ω | rfl
  have hbound (t : ℕ) : eventMass (Q t)
      (familyFailure (sample t) lowerEndpoint upperEndpoint (ρ t) (hR t) ε) ≤
      (n : ℝ) / (2 : ℝ)^(h t) +
        (n.choose 2 : ℝ) * (3/(R t : ℝ) + 4/(L t : ℝ)) / ε^2 :=
    simultaneous_nleaf_risk n (L t) (R t) (h t) (hL t) (hRpos t) (hR t) (hm t)
      (Q t) (sample t) (ρ t) (hρ0 t) (hρ1 t) (hleaf t) (hpair t) ε hε
  exact squeeze_zero hnon hbound (finite_budget_tendsto_zero n ε h R L hh hRt hLt)

end DivergingKmers
