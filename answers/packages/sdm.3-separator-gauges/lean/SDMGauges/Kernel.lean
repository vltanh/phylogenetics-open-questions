import SDMGauges.Defs

namespace SDMGauges

open scoped BigOperators

variable {r : ℕ}

theorem inverseTotal_pos (θ : Rates r) (hθ : PositiveRates θ) :
    0 < inverseTotal θ := by
  apply add_pos_of_pos_of_nonneg (inv_pos.mpr hθ.1)
  exact Finset.sum_nonneg fun p _ => le_of_lt (inv_pos.mpr (hθ.2 p))

theorem scale_pos (θ : Rates r) (hθ : PositiveRates θ) : 0 < scale θ := by
  exact div_pos (by positivity) (inverseTotal_pos θ hθ)

theorem canonical_normalization (θ : Rates r) (hθ : PositiveRates θ) :
    scale θ / θ.hub + ∑ p, scale θ / θ.spoke p = (r : ℝ) + 1 := by
  have hq : inverseTotal θ ≠ 0 := ne_of_gt (inverseTotal_pos θ hθ)
  calc
    scale θ / θ.hub + ∑ p, scale θ / θ.spoke p =
        scale θ * inverseTotal θ := by
          simp [inverseTotal, div_eq_mul_inv, mul_add, Finset.mul_sum]
    _ = (r : ℝ) + 1 := div_mul_cancel₀ _ hq

theorem agreement_core {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    {s : Parameters r} (h : Agreement D dxy θ s) (p : Fin r)
    (i j : Fin 4) (hij : i ≠ j) : coreResidual D θ s p i j = 0 := by
  simpa [residual, hij] using h (Sum.inl (p, i, j))

/- The quartet identity is derived from the four observed core residuals. -/
theorem effective_rates_equal {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    {s : Parameters r} (hD : ResolvedCores D) (h : Agreement D dxy θ s)
    (p : Fin r) : s.spokeRate p * θ.spoke p = s.hubRate * θ.hub := by
  have h01 := agreement_core h p 0 1 (by decide)
  have h23 := agreement_core h p 2 3 (by decide)
  have h02 := agreement_core h p 0 2 (by decide)
  have h13 := agreement_core h p 1 3 (by decide)
  have hz : (s.hubRate * θ.hub - s.spokeRate p * θ.spoke p) * contrast D p = 0 := by
    dsimp [coreResidual] at h01 h23 h02 h13
    dsimp [contrast]
    nlinarith [h01, h23, h02, h13]
  have he := (mul_eq_zero.mp hz).resolve_right (hD p)
  linarith

theorem rates_identified {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    {s : Parameters r} (hθ : PositiveRates θ) (hD : ResolvedCores D)
    (hn : Normalized s) (ha : Agreement D dxy θ s) :
    s.hubRate = scale θ / θ.hub ∧
      ∀ p, s.spokeRate p = scale θ / θ.spoke p := by
  let c := s.hubRate * θ.hub
  have hh : c / θ.hub = s.hubRate := by
    dsimp [c]
    exact mul_div_cancel_right₀ _ (ne_of_gt hθ.1)
  have hp (p : Fin r) : c / θ.spoke p = s.spokeRate p := by
    rw [show c = s.spokeRate p * θ.spoke p from (effective_rates_equal hD ha p).symm]
    exact mul_div_cancel_right₀ _ (ne_of_gt (hθ.2 p))
  have hsum : c * inverseTotal θ = (r : ℝ) + 1 := by
    calc
      c * inverseTotal θ = c / θ.hub + ∑ p, c / θ.spoke p := by
        simp [inverseTotal, div_eq_mul_inv, mul_add, Finset.mul_sum]
      _ = s.hubRate + ∑ p, s.spokeRate p := by simp only [hh, hp]
      _ = (r : ℝ) + 1 := hn.1
  have hc : c = scale θ := by
    apply (eq_div_iff (ne_of_gt (inverseTotal_pos θ hθ))).mpr
    exact hsum
  constructor
  · simpa [hc] using hh.symm
  · intro p
    simpa [hc] using (hp p).symm

theorem four_offsets_zero (a : Fin 4 → ℝ)
    (h : ∀ i j, i ≠ j → a i + a j = 0) : ∀ i, a i = 0 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  have h03 := h 0 3 (by decide)
  intro i
  fin_cases i <;> norm_num at * <;> linarith

theorem core_offsets_identified {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    {s : Parameters r} (hD : ResolvedCores D) (hn : Normalized s)
    (ha : Agreement D dxy θ s) :
    (∀ p i, s.coreOffset p i = 0) ∧ (∀ p i, s.hubOffset p i = 0) := by
  have hc (p : Fin r) : ∀ i, s.coreOffset p i = 0 := by
    apply four_offsets_zero
    intro i j hij
    have he := effective_rates_equal hD ha p
    have hr := agreement_core ha p i j hij
    have hi := hn.2.1 p i
    have hj := hn.2.1 p j
    have heD := congrArg (fun z : ℝ => z * D p i j) he
    dsimp [coreResidual] at hr
    nlinarith [heD]
  refine ⟨hc, ?_⟩
  intro p i
  have hi := hn.2.1 p i
  rw [hc p i] at hi
  linarith

theorem gauge_normalized (θ : Rates r) (hθ : PositiveRates θ)
    (t : Fin r → ℝ) (ht : (∑ p, t p) = 0) : Normalized (gauge θ t) := by
  refine ⟨canonical_normalization θ hθ, ?_, ?_, ?_, ?_, ?_⟩
  · intro p i; simp [gauge]
  · exact ht
  · simpa [gauge, Finset.sum_neg_distrib] using congrArg Neg.neg ht
  · intro p; simp [gauge]
  · simp [gauge]

theorem gauge_agreement (D : CoreData r) (dxy : ℝ) (θ : Rates r)
    (hθ : PositiveRates θ) (t : Fin r → ℝ) : Agreement D dxy θ (gauge θ t) := by
  have hh : scale θ / θ.hub * θ.hub = scale θ :=
    div_mul_cancel₀ _ (ne_of_gt hθ.1)
  have hp (p : Fin r) : scale θ / θ.spoke p * θ.spoke p = scale θ :=
    div_mul_cancel₀ _ (ne_of_gt (hθ.2 p))
  intro e
  rcases e with ⟨p, i, j⟩ | ⟨p, q⟩
  · by_cases hij : i = j
    · simp [residual, hij]
    · simp only [residual, if_neg hij, coreResidual, gauge, ← mul_assoc,
        hh, hp, add_zero, sub_self]
  · dsimp [residual, satelliteResidual, gauge]
    rw [← mul_assoc, ← mul_assoc, hp p, hp q]
    ring

theorem full_kernel {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    (hθ : PositiveRates θ) (hD : ResolvedCores D) (s : Parameters r) :
    (Normalized s ∧ Agreement D dxy θ s) ↔ GaugeForm θ s := by
  constructor
  · rintro ⟨hn, ha⟩
    obtain ⟨hh, hp⟩ := rates_identified hθ hD hn ha
    obtain ⟨hc, hb⟩ := core_offsets_identified hD hn ha
    have hy (p : Fin r) : s.yOffset p = -s.xOffset p := by
      have hr := hn.2.2.2.2.1 p
      simp only [hc, Finset.sum_const_zero, zero_add] at hr
      linarith
    refine ⟨s.xOffset, hn.2.2.1, ?_⟩
    cases s
    simp only [gauge, Parameters.mk.injEq]
    exact ⟨hh, funext hp, funext fun p => funext (hb p),
      funext fun p => funext (hc p), trivial, funext hy⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨gauge_normalized θ hθ t ht, gauge_agreement D dxy θ hθ t⟩

theorem score_nonneg (w : Comparison r → ℝ) (hw : ∀ e, 0 ≤ w e)
    (D : CoreData r) (dxy : ℝ) (θ : Rates r) (s : Parameters r) :
    0 ≤ score w D dxy θ s := by
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)

theorem score_zero_iff (w : Comparison r → ℝ) (hw : ∀ e, 0 < w e)
    (D : CoreData r) (dxy : ℝ) (θ : Rates r) (s : Parameters r) :
    score w D dxy θ s = 0 ↔ Agreement D dxy θ s := by
  constructor
  · intro hz e
    have ht : w e * (residual D dxy θ s e) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => mul_nonneg (le_of_lt (hw a)) (sq_nonneg _))).mp hz e
          (Finset.mem_univ e)
    by_contra hn
    have hp := mul_pos (hw e) (sq_pos_of_ne_zero hn)
    linarith
  · intro ha
    unfold score
    apply Finset.sum_eq_zero
    intro e _
    rw [ha e]
    ring

theorem weighted_minimizers {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    (hθ : PositiveRates θ) (hD : ResolvedCores D)
    (w : Comparison r → ℝ) (hw : ∀ e, 0 < w e) (s : Parameters r) :
    (Normalized s ∧ score w D dxy θ s = 0) ↔ GaugeForm θ s := by
  rw [score_zero_iff w hw]
  exact full_kernel hθ hD s

theorem global_minimizers {D : CoreData r} {dxy : ℝ} {θ : Rates r}
    (hθ : PositiveRates θ) (hD : ResolvedCores D)
    (w : Comparison r → ℝ) (hw : ∀ e, 0 < w e) (s : Parameters r) :
    (Normalized s ∧ ∀ v : Parameters r, Normalized v →
      score w D dxy θ s ≤ score w D dxy θ v) ↔ GaugeForm θ s := by
  have hz : score w D dxy θ (gauge θ (fun _ => 0)) = 0 :=
    (score_zero_iff w hw D dxy θ _).mpr (gauge_agreement D dxy θ hθ _)
  constructor
  · rintro ⟨hn, hmin⟩
    have hu := hmin (gauge θ (fun _ => 0)) (gauge_normalized θ hθ _ (by simp))
    rw [hz] at hu
    have hl := score_nonneg w (fun e => le_of_lt (hw e)) D dxy θ s
    exact (weighted_minimizers hθ hD w hw s).mp ⟨hn, le_antisymm hu hl⟩
  · intro hg
    obtain ⟨hn, hs⟩ := (weighted_minimizers hθ hD w hw s).mpr hg
    refine ⟨hn, ?_⟩
    intro v _
    rw [hs]
    exact score_nonneg w (fun e => le_of_lt (hw e)) D dxy θ v

end SDMGauges
