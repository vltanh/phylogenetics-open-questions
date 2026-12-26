module
public import SmallDuplication.LowILS
public import SmallDuplication.Moments

@[expose] public noncomputable section

open MeasureTheory

namespace SmallDuplication

private lemma fast_square {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {C : CoupledDLCoal (Ω := Ω) n} {S : Quartet n → Split} {D : Distances n}
    {R : Rates} {P : CalendarPaths n} {gamma : ℝ}
    (h : DLCoalLaws C S D R) (low : LowILSLaws C S D R P gamma) (w : Ω) :
    (fastLowerMargin C low.unsorted w)^2 ≤ (pureCount (C.family w) : ℝ)^2 := by
  classical
  unfold fastLowerMargin
  split
  · next hw =>
      have hn : 1 ≤ pureCount (C.family w) :=
        (show 1 ≤ leafCount (C.family w) from low.sorted_nonempty w hw).trans (h.leafCount_le w)
      exact pow_le_pow_left₀ zero_le_one (by exact_mod_cast hn) _
  · split
    · rw [neg_sq]
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _

theorem fast_integrable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (low : LowILSLaws C S D R P gamma) :
    Integrable (fastLowerMargin C low.unsorted) C.law ∧
    Integrable (fun w => (fastLowerMargin C low.unsorted w)^2) C.law := by
  classical
  let _ := h.isProbability
  obtain ⟨h₁, h₂, _, _⟩ := pure_moments C S D R h hp
  have hbad := Integrable.piecewise h.nonempty_measurable.nullMeasurableSet
    h₁.neg.integrableOn (integrable_const (0 : ℝ)).integrableOn
  have hf : Integrable (fastLowerMargin C low.unsorted) C.law := by
    exact Integrable.piecewise
      (low.measurable_loss.union low.measurable_unsorted).compl.nullMeasurableSet
      (integrable_const (1 : ℝ)).integrableOn hbad.integrableOn
  refine ⟨hf, h₂.mono' (hf.aestronglyMeasurable.pow 2) (ae_of_all _ fun w => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact fast_square h low w

private lemma fast_empty {n : ℕ} (F : Family n) (r : Option (Edge F.tree))
    (S : Quartet n → Split) (Q : Quartet n) (b : Split) (he : ¬ 0 < leafCount F) :
    margin F r S Q b = 0 := by
  classical
  cases r with
  | none => simp [margin, score]
  | some e =>
    have empty (s : Split) : classes e Q s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨q, _, _, hq, _⟩ := (Finset.mem_filter.mp hu).2
      apply he
      apply Finset.card_pos.mpr
      exact ⟨q 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hq.1 0]⟩⟩
    simp [margin, score, empty]

private lemma capped_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {F G : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₂ : Integrable (fun w => (f w)^2) μ) (hf₀ : ∀ w, 0 ≤ f w) (hg₀ : ∀ w, 0 ≤ g w)
    (hF : (∫ w, (f w)^2 ∂μ) ≤ F) (hG : (∫ w, g w ∂μ) ≤ G) :
    (∫ w, f w * min 1 (g w) ∂μ) ≤ Real.sqrt (F * G) := by
  have hm : AEStronglyMeasurable (fun w => min 1 (g w)) μ :=
    (aemeasurable_const.min hg.aemeasurable).aestronglyMeasurable
  have hm₀ (w : Ω) : 0 ≤ min 1 (g w) := le_min zero_le_one (hg₀ w)
  have hcap (w : Ω) : (min 1 (g w))^2 ≤ g w := by
    rw [sq]
    exact (mul_le_of_le_one_left (hm₀ w) (min_le_left _ _)).trans (min_le_right _ _)
  have hsq : Integrable (fun w => (min 1 (g w))^2) μ := by
    refine hg.mono' (hm.pow 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcap w
  have htwo := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := f) (g := fun w => min 1 (g w)) (μ := μ) (ae_of_all _ hf₀) (ae_of_all _ hm₀)
    (by simpa using (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf₂)
    (by simpa using (memLp_two_iff_integrable_sq hm).mpr hsq)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at htwo
  have hfpos : 0 ≤ (∫ w, (f w)^2 ∂μ) := integral_nonneg fun w => sq_nonneg _
  have hgpos : 0 ≤ (∫ w, (min 1 (g w))^2 ∂μ) := integral_nonneg fun w => sq_nonneg _
  refine htwo.trans ?_
  rw [← Real.sqrt_mul hfpos]
  exact Real.sqrt_le_sqrt (mul_le_mul hF ((integral_mono hsq hg hcap).trans hG)
    hgpos (hfpos.trans hF))

private lemma fast_indicator {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (A : Set Ω) (w : Ω) :
    1 - (lossEvent C).indicator (copiesPlusOne C) w -
      (A \ lossEvent C).indicator (copiesPlusOne C) w ≤ fastLowerMargin C A w := by
  classical
  have hbad (hw : w ∈ lossEvent C ∪ A) :
      1 - copiesPlusOne C w ≤ fastLowerMargin C A w := by
    rw [fastLowerMargin, ite_eq_right (not_not.mpr hw), copiesPlusOne]
    split <;> linarith [Nat.cast_nonneg (α := ℝ) (pureCount (C.family w))]
  by_cases hl : w ∈ lossEvent C
  · rw [Set.indicator_of_mem hl, Set.indicator_of_notMem (show w ∉ A \ lossEvent C from
      fun h => h.2 hl), sub_zero]
    exact hbad (Or.inl hl)
  · rw [Set.indicator_of_notMem hl, sub_zero]
    by_cases hu : w ∈ A
    · rw [Set.indicator_of_mem (show w ∈ A \ lossEvent C from ⟨hu, hl⟩)]
      exact hbad (Or.inr hu)
    · rw [Set.indicator_of_notMem (show w ∉ A \ lossEvent C from fun h => hu h.1), sub_zero,
        fastLowerMargin, ite_eq_left (show w ∉ lossEvent C ∪ A from fun h => h.elim hl hu)]

private lemma fast_mean {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (low : LowILSLaws C S D R P gamma) (hf : Integrable (fastLowerMargin C low.unsorted) C.law) :
    fastMargin D R P gamma ≤ (∫ w, fastLowerMargin C low.unsorted w ∂C.law) := by
  let _ := h.isProbability
  obtain ⟨h₁, h₂, hμ, hM⟩ := pure_moments C S D R h hp
  have hc : Integrable (copiesPlusOne C) C.law := h₁.add (integrable_const _)
  have hconst : Integrable (fun _ => (1 : ℝ)) C.law := integrable_const _
  have hcopy : (fun w => (copiesPlusOne C w)^2) =
      fun w => (pureCount (C.family w) : ℝ)^2 + 2 * (pureCount (C.family w) : ℝ) + 1 := by
    funext w
    unfold copiesPlusOne
    ring
  have htotal : Integrable (fun w => (pureCount (C.family w) : ℝ)^2 +
      2 * (pureCount (C.family w) : ℝ)) C.law := h₂.add (h₁.const_mul 2)
  have hsq : Integrable (fun w => (copiesPlusOne C w)^2) C.law := by
    rw [hcopy]
    exact htotal.add hconst
  have hcs : (∫ w, (copiesPlusOne C w)^2 ∂C.law) ≤
      secondBound D R + 2 * physicalCopyMean D R + 1 := by
    rw [hcopy, integral_add htotal hconst]
    rw [integral_add h₂ (h₁.const_mul 2), integral_const_mul, hμ, integral_const]
    simp
    exact hM
  have hgap := low.sorting_condition.trans
    (capped_integral hc low.gap_integrable hsq (by intro w; unfold copiesPlusOne; positivity)
      low.gap_nonneg hcs low.spine_expectation)
  have hs := low.measurable_unsorted.diff low.measurable_loss
  have hl := hc.indicator low.measurable_loss
  have hu := hc.indicator hs
  have hfirst : Integrable (fun w => 1 - (lossEvent C).indicator (copiesPlusOne C) w)
      C.law := hconst.sub hl
  have hle := integral_mono (hfirst.sub hu) hf (fast_indicator C low.unsorted)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hfirst hu] at hle
  rw [integral_sub hconst hl, integral_const, integral_indicator low.measurable_loss,
    integral_indicator hs] at hle
  rw [show C.law.real Set.univ = 1 by simp, one_smul] at hle
  unfold fastMargin
  exact (sub_le_sub (sub_le_sub le_rfl low.loss_exposure) hgap).trans hle

theorem fast_moments_of_bound {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C S D R P gamma)
    (bound : ∀ w (Q : Quartet n) (b : Split) (r : Option (Edge (C.family w).tree)),
      AllowedRoot (C.family w) r → -(pureCount (C.family w) : ℝ) ≤ margin (C.family w) r S Q b) :
    (∀ w (Q : Quartet n) (b : Split), b ≠ S Q →
      ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
        fastLowerMargin C low.unsorted w ≤ margin (C.family w) r S Q b) ∧
    fastMargin D R P gamma ≤ (∫ w, fastLowerMargin C low.unsorted w ∂C.law) ∧
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R := by
  have _ := hg
  obtain ⟨hf, hs⟩ := fast_integrable C S D R P gamma h hp low
  obtain ⟨_, h₂, _, hM⟩ := pure_moments C S D R h hp
  refine ⟨?_, fast_mean C S D R P gamma h hp low hf,
    (integral_mono hs h₂ (fast_square h low)).trans hM⟩
  intro w Q b hb r hr
  unfold fastLowerMargin
  split
  · next hw => exact low.sorted_margin w hw Q b hb r hr
  · split
    · exact bound w Q b r hr
    · next hw => exact (fast_empty (C.family w) r S Q b hw).symm.le

end SmallDuplication
