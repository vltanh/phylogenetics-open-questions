module
public import IndelMoments.Defs
public import IndelMoments.TreeLexTopologyObserved

@[expose] public section

namespace IndelMoments.Tree

noncomputable section

-- BEGIN NORMALIZED TREE METRIC DEFINITIONS
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- END NORMALIZED TREE METRIC DEFINITIONS

theorem edgeNormalizedCorrelation_pos (θ : Parameters) (hθ : θ.Positive) :
    0 < edgeNormalizedCorrelation θ :=
  div_pos (sq_pos_of_pos (positive_attenuation θ hθ)) (positive_growth θ hθ)

theorem edgeNormalizedCorrelation_le_one (θ : Parameters) (hθ : θ.Positive) :
    edgeNormalizedCorrelation θ ≤ 1 := by
  have hs := positive_growth θ hθ
  have ha := positive_attenuation θ hθ
  rcases hθ.1 with ⟨hp, hp₁, hr, hr₁, hu, hu₁⟩
  have hap : attenuation θ ≤ θ.survival := by
    simpa [attenuation] using mul_le_mul_of_nonneg_left hr₁ hp
  have ha₁ : attenuation θ ≤ 1 := le_trans hap hp₁
  have hsq : attenuation θ ^ 2 ≤ attenuation θ := by
    nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr ha₁)]
  unfold edgeNormalizedCorrelation
  apply (div_le_iff₀ hs).mpr
  unfold growth
  nlinarith

/-- The observable attenuation has a zero-length edge precisely for a full
identity channel, not for a pure-substitution edge with correlation below one. Formal part of `prop:tree-normalized`. -/
theorem edgeNormalizedCorrelation_eq_one_iff (θ : Parameters) (hθ : θ.Positive) :
    edgeNormalizedCorrelation θ = 1 ↔
      θ.survival = 1 ∧ θ.insertion = 0 ∧ θ.correlation = 1 := by
  have hs := positive_growth θ hθ
  have ha := positive_attenuation θ hθ
  rcases hθ.1 with ⟨hp, hp₁, hr, hr₁, hu, hu₁⟩
  constructor
  · intro h
    change attenuation θ ^ 2 / growth θ = 1 at h
    have hsqeq : attenuation θ ^ 2 = θ.survival + θ.insertion := by
      have he := (div_eq_iff (ne_of_gt hs)).mp h
      simpa only [one_mul, growth] using he
    have hap : attenuation θ ≤ θ.survival := by
      simpa [attenuation] using mul_le_mul_of_nonneg_left hr₁ hp
    have ha₁ : attenuation θ ≤ 1 := le_trans hap hp₁
    have hsq : attenuation θ ^ 2 ≤ attenuation θ := by
      nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr ha₁)]
    have haeq : attenuation θ = θ.survival := by nlinarith
    have hu0 : θ.insertion = 0 := by nlinarith
    have hfactor : attenuation θ * (1 - attenuation θ) = 0 := by nlinarith
    have haone : attenuation θ = 1 := by
      have := (mul_eq_zero.mp hfactor).resolve_left (ne_of_gt ha)
      linarith
    have hpone : θ.survival = 1 := haeq.symm.trans haone
    refine ⟨hpone, hu0, ?_⟩
    simpa [attenuation, hpone] using haone
  · rintro ⟨hpone, hu0, hrone⟩
    simp [edgeNormalizedCorrelation, attenuation, growth, hpone, hu0, hrone]

theorem pathNormalizedCorrelation_formula (path : List Parameters) :
    pathNormalizedCorrelation path = pathAttenuation path ^ 2 / pathGrowth path := by
  induction path with
  | nil => simp [pathNormalizedCorrelation, pathAttenuation, pathGrowth]
  | cons θ rest ih =>
      simp only [pathNormalizedCorrelation, pathAttenuation, pathGrowth,
        edgeNormalizedCorrelation, ih, div_mul_div_comm, mul_pow]

theorem pathNormalizedCorrelation_pos (path : List Parameters) (hp : PathPositive path) :
    0 < pathNormalizedCorrelation path := by
  rw [pathNormalizedCorrelation_formula]
  exact div_pos (sq_pos_of_pos (pathAttenuation_pos path hp)) (pathGrowth_pos path hp)

theorem pathNormalizedCorrelation_le_one (path : List Parameters) (hp : PathPositive path) :
    pathNormalizedCorrelation path ≤ 1 := by
  revert hp
  induction path with
  | nil => intro hp; simp [pathNormalizedCorrelation]
  | cons θ rest ih =>
      intro hp
      have ht := hp θ (by simp)
      have hr : PathPositive rest := fun η hη => hp η (by simp [hη])
      simpa only [pathNormalizedCorrelation, one_mul] using
        mul_le_mul (edgeNormalizedCorrelation_le_one θ ht) (ih hr)
          (le_of_lt (pathNormalizedCorrelation_pos rest hr)) (by norm_num : (0 : ℝ) ≤ 1)

/-- Exact multiplicative tree-metric identity derived from actual emitted
strings. The factors equal one only on full identity edges. -/
theorem normalized_sign_factorization (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    normalizedSignMoment trunk left right m =
      pathNormalizedCorrelation left * pathNormalizedCorrelation right := by
  unfold normalizedSignMoment
  rw [fork_sign_moment, fork_left_length, fork_right_length,
    pathNormalizedCorrelation_formula, pathNormalizedCorrelation_formula]
  have hM := ne_of_gt (nodeMean_pos trunk m hm ht)
  have hL := ne_of_gt (pathGrowth_pos left hl)
  have hR := ne_of_gt (pathGrowth_pos right hr)
  field_simp [hM, hL, hR]
  <;> ring

/-- Formal part of `prop:tree-normalized`. -/
theorem actual_tree_normalized_sign_factorization (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    (observedTreeMoment context left right m signStat signStat) ^ 2 /
      (observedTreeMoment context left right m lengthStat (fun _ => 1) *
        observedTreeMoment context left right m (fun _ => 1) lengthStat) =
      pathNormalizedCorrelation (tipPath left) * pathNormalizedCorrelation (tipPath right) := by
  unfold observedTreeMoment
  rw [tree_observed_fork_moment context left right htree m lengthStat (fun _ => 1),
    tree_observed_fork_moment context left right htree m (fun _ => 1) lengthStat]
  simp only [tree_observed_fork_moment context left right htree m]
  exact normalized_sign_factorization _ _ _ _ hm ht hl hr

end

end IndelMoments.Tree
