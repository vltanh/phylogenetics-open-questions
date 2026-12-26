import SDMGauges.Kernel

namespace SDMGauges

open scoped BigOperators

theorem balanced_sum {m : ℕ} (u : Fin m → ℝ) :
    (∑ p, balanced u p) = 0 := by
  simp [Fin.sum_univ_succ, balanced]

theorem balanced_tail {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    balanced u i.succ = u i := by simp [balanced]

theorem balanced_reconstruct {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht : (∑ p, t p) = 0) : balanced (fun i : Fin m => t i.succ) = t := by
  funext p
  refine Fin.cases ?_ (fun i => by simp [balanced]) p
  have hs : t 0 + ∑ i : Fin m, t i.succ = 0 := by
    simpa only [Fin.sum_univ_succ] using ht
  simp only [balanced, Fin.cases_zero]
  linarith

/- The free coordinates are the satellite offsets on all nonreference spokes. -/
theorem free_coordinate_parameterization {m : ℕ} {D : CoreData (m + 1)}
    {dxy : ℝ} {θ : Rates (m + 1)} (hθ : PositiveRates θ)
    (hD : ResolvedCores D) (s : Parameters (m + 1)) :
    (Normalized s ∧ Agreement D dxy θ s) ↔
      ∃! u : Fin m → ℝ, s = gauge θ (balanced u) := by
  constructor
  · intro hs
    obtain ⟨t, ht, hst⟩ := (full_kernel hθ hD s).mp hs
    refine ⟨(fun i => t i.succ), ?_, ?_⟩
    · simpa [balanced_reconstruct t ht] using hst
    · intro u hu
      funext i
      have he := congrArg (fun z : Parameters (m + 1) => z.xOffset i.succ)
        (hu.symm.trans hst)
      simpa [gauge, balanced] using he
  · rintro ⟨u, rfl, _⟩
    exact ⟨gauge_normalized θ hθ _ (balanced_sum u),
      gauge_agreement D dxy θ hθ _⟩

theorem anchors_fix_kernel {m : ℕ} {D : CoreData (m + 1)}
    {dxy : ℝ} {θ : Rates (m + 1)} (hθ : PositiveRates θ)
    (hD : ResolvedCores D) (s : Parameters (m + 1)) :
    (Normalized s ∧ Agreement D dxy θ s ∧ Anchored s) ↔
      s = gauge θ (fun _ => 0) := by
  constructor
  · rintro ⟨hn, ha, hanchor⟩
    obtain ⟨t, ht, rfl⟩ := (full_kernel hθ hD s).mp ⟨hn, ha⟩
    have htail : ∀ i : Fin m, t i.succ = 0 := by
      intro i
      have hi := hanchor i
      dsimp [gauge] at hi
      linarith
    have ht0 : t = fun _ => 0 := by
      rw [← balanced_reconstruct t ht]
      funext p
      refine Fin.cases ?_ (fun i => by simp [balanced, htail]) p
      simp [balanced, htail]
    rw [ht0]
  · rintro rfl
    exact ⟨gauge_normalized θ hθ _ (by simp),
      gauge_agreement D dxy θ hθ _, fun i => by simp [gauge]⟩

/- Omitting any one proposed anchor leaves an arbitrary real coordinate. -/
theorem anchors_irredundant {m : ℕ} (θ : Rates (m + 1))
    (hθ : PositiveRates θ) (D : CoreData (m + 1)) (dxy : ℝ)
    (i : Fin m) (z : ℝ) (hz : z ≠ 0) :
    ∃ s : Parameters (m + 1), Normalized s ∧ Agreement D dxy θ s ∧
      (∀ j : Fin m, j ≠ i → s.xOffset j.succ = s.yOffset j.succ) ∧
      s.xOffset i.succ ≠ s.yOffset i.succ := by
  let u : Fin m → ℝ := fun j => if j = i then z else 0
  refine ⟨gauge θ (balanced u), gauge_normalized θ hθ _ (balanced_sum u),
    gauge_agreement D dxy θ hθ _, ?_, ?_⟩
  · intro j hji
    simp [gauge, balanced, u, hji]
  · simp only [gauge, balanced, Fin.cases_succ, u, if_pos rfl]
    intro he
    simp only [ite_true] at he
    apply hz
    linarith

/- The published count condition has positive slack for every r >= 2. -/
theorem overlap_count_slack (r : ℝ) :
    (6 * r + (r - 1)) + (4 * r + 2) - (4 * r + 6 * r) = r + 1 := by ring

theorem quartet_ratio (a b κ : ℝ) (hb : b ≠ 0) (hκ : κ ≠ 0) :
    (a * κ) / (b * κ) = a / b := by
  field_simp

/- Closed-form calibration from observed quartet ratios. -/
theorem ratio_calibration {r : ℕ} (θ : Rates r) (hθ : PositiveRates θ) :
    ((r : ℝ) + 1) / (1 + ∑ p, θ.hub / θ.spoke p) = scale θ / θ.hub := by
  have hh : θ.hub ≠ 0 := ne_of_gt hθ.1
  have hq : inverseTotal θ ≠ 0 := ne_of_gt (inverseTotal_pos θ hθ)
  have hd : 1 + ∑ p, θ.hub / θ.spoke p = θ.hub * inverseTotal θ := by
    simp [inverseTotal, mul_add, Finset.mul_sum, div_eq_mul_inv, hh]
  rw [hd]
  dsimp [scale]
  field_simp

end SDMGauges
