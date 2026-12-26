module
public import IndelMoments.Defs
public import IndelMoments.TreeObservedRecovery

@[expose] public section

namespace IndelMoments.Tree

noncomputable section

attribute [local instance] Classical.propDecidable

-- BEGIN INDEL QUOTIENT DEFINITIONS
/- This condition removes indels, but imposes no restriction on substitution. -/
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

/- Used only for indel coefficients and survival products. This operation does
not replace the original sign process by an independent process on a star. -/
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- END INDEL QUOTIENT DEFINITIONS

theorem offspringVariance_nonneg (θ : Parameters) (hθ : θ.Valid) :
    0 ≤ offspringVariance θ := by
  rcases hθ with ⟨hp, hp₁, hr, hr₁, hu, hu₁⟩
  exact add_nonneg (mul_nonneg hp (sub_nonneg.mpr hp₁))
    (mul_nonneg hu (sub_nonneg.mpr hu₁))

/-- Positive survival leaves exactly two zero-offspring-variance possibilities. Formal part of `lem:tree-lex`. -/
theorem zero_offspringVariance_iff (θ : Parameters) (hθ : θ.Positive) :
    offspringVariance θ = 0 ↔
      θ.survival = 1 ∧ (θ.insertion = 0 ∨ θ.insertion = 1) := by
  rcases hθ with ⟨⟨hp, hp₁, hr, hr₁, hu, hu₁⟩, hp₀, hr₀⟩
  constructor
  · intro hv
    have ha : 0 ≤ θ.survival * (1 - θ.survival) :=
      mul_nonneg hp (sub_nonneg.mpr hp₁)
    have hb : 0 ≤ θ.insertion * (1 - θ.insertion) :=
      mul_nonneg hu (sub_nonneg.mpr hu₁)
    have hpterm : θ.survival * (1 - θ.survival) = 0 := by
      unfold offspringVariance at hv
      linarith
    have hpone : θ.survival = 1 := by
      have := (mul_eq_zero.mp hpterm).resolve_left (ne_of_gt hp₀)
      linarith
    refine ⟨hpone, ?_⟩
    have huterm : θ.insertion * (1 - θ.insertion) = 0 := by
      simpa [offspringVariance, hpone] using hv
    rcases mul_eq_zero.mp huterm with hu0 | hu1
    · exact Or.inl hu0
    · exact Or.inr (by linarith)
  · rintro ⟨hpone, hu⟩
    rcases hu with hu0 | hu1
    · simp [offspringVariance, hpone, hu0]
    · simp [offspringVariance, hpone, hu1]

theorem pure_coefficients (θ : Parameters) (hθ : PureIndel θ) :
    growth θ = 1 ∧ offspringVariance θ = 0 := by
  rcases hθ with ⟨hp, hu⟩
  simp [growth, offspringVariance, hp, hu]

theorem pure_path_coefficients (path : List Parameters) (hp : PurePath path) :
    pathGrowth path = 1 ∧ pathIntercept path = 0 ∧ pathSurvival path = 1 := by
  revert hp
  induction path with
  | nil => intro hp; simp [pathGrowth, pathIntercept, pathSurvival]
  | cons θ rest ih =>
      intro hp
      have hθ := hp θ (by simp)
      have hr := ih (fun η hη => hp η (by simp [hη]))
      simp [pathGrowth, pathIntercept, pathSurvival, growth,
        hθ.1, hθ.2, hr.1, hr.2.1, hr.2.2]

theorem node_pure_step (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hθ : PureIndel θ) :
    nodeMean (trunk ++ [θ]) m = nodeMean trunk m ∧
      nodeVariance (trunk ++ [θ]) m = nodeVariance trunk m := by
  rcases pure_coefficients θ hθ with ⟨hg, hv⟩
  simp only [node_mean_step, node_variance_step, hg, hv, one_pow, one_mul,
    zero_mul, add_zero, and_self]

theorem node_pure_extension (trunk extension : List Parameters) (m : ℕ)
    (he : PurePath extension) :
    nodeMean (trunk ++ extension) m = nodeMean trunk m ∧
      nodeVariance (trunk ++ extension) m = nodeVariance trunk m := by
  revert he
  induction extension generalizing trunk with
  | nil => intro he; simp
  | cons θ rest ih =>
      intro he
      have hfirst := node_pure_step trunk θ m (he θ (by simp))
      have hrest := ih (trunk ++ [θ]) (fun η hη => he η (by simp [hη]))
      constructor
      · simpa [List.append_assoc] using hrest.1.trans hfirst.1
      · simpa [List.append_assoc] using hrest.2.trans hfirst.2

theorem nodeLabel_pure_step (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hθ : PureIndel θ) : nodeLabel (trunk ++ [θ]) m = nodeLabel trunk m := by
  rcases node_pure_step trunk θ m hθ with ⟨hM, hV⟩
  simp only [nodeLabel, hM, hV]

theorem nodeLabel_step_lt_of_not_pure (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive)
    (hpure : ¬ PureIndel θ) : nodeLabel trunk m < nodeLabel (trunk ++ [θ]) m := by
  have hM := nodeMean_pos trunk m hm ht
  have hs := positive_growth θ hθ
  rcases lt_or_eq_of_le (offspringVariance_nonneg θ hθ.1) with hv | hv
  · apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inl (node_relative_variance_strict trunk θ m hm ht hθ hv)
  · have hv0 : offspringVariance θ = 0 := hv.symm
    obtain ⟨hp, hu⟩ := (zero_offspringVariance_iff θ hθ).mp hv0
    rcases hu with hu | hu
    · exact False.elim (hpure ⟨hp, hu⟩)
    · apply Prod.Lex.toLex_lt_toLex.mpr
      right
      constructor
      · rw [node_variance_step, node_mean_step,
          normalized_variance_increment _ _ _ _ (ne_of_gt hM) (ne_of_gt hs),
          hv0, zero_div, add_zero]
      · rw [node_mean_step]
        simp only [growth, hp, hu]
        linarith

theorem nodeLabel_step_le (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive) :
    nodeLabel trunk m ≤ nodeLabel (trunk ++ [θ]) m := by
  by_cases hp : PureIndel θ
  · rw [nodeLabel_pure_step trunk θ m hp]
  · exact le_of_lt (nodeLabel_step_lt_of_not_pure trunk θ m hm ht hθ hp)

/-- Formal part of `lem:tree-lex`. -/
theorem nodeLabel_step_eq_iff (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive) :
    nodeLabel (trunk ++ [θ]) m = nodeLabel trunk m ↔ PureIndel θ := by
  constructor
  · intro heq
    by_contra hp
    have hlt := nodeLabel_step_lt_of_not_pure trunk θ m hm ht hθ hp
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · exact nodeLabel_pure_step trunk θ m

/-- Formal part of `lem:tree-lex`. -/
theorem nodeLabel_step_lt_iff (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive) :
    nodeLabel trunk m < nodeLabel (trunk ++ [θ]) m ↔ ¬ PureIndel θ := by
  constructor
  · intro hlt hp
    rw [nodeLabel_pure_step trunk θ m hp] at hlt
    exact lt_irrefl _ hlt
  · exact nodeLabel_step_lt_of_not_pure trunk θ m hm ht hθ

theorem nodeLabel_extension_le (trunk extension : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (he : PathPositive extension) :
    nodeLabel trunk m ≤ nodeLabel (trunk ++ extension) m := by
  revert ht he
  induction extension generalizing trunk with
  | nil => intro ht he; simp
  | cons θ rest ih =>
      intro ht he
      have hθ := he θ (by simp)
      have ht' := pathPositive_append trunk [θ] ht
        (pathPositive_cons θ [] hθ (by simp [PathPositive]))
      have hfirst := nodeLabel_step_le trunk θ m hm ht hθ
      have hrest := ih (trunk ++ [θ]) ht' (fun η hη => he η (by simp [hη]))
      simpa [List.append_assoc] using le_trans hfirst hrest

/-- Exactly the active indel edges cause strict growth of the lexicographic
length-moment label; intervening pure-substitution edges are harmless. -/
theorem nodeLabel_extension_lt (trunk extension : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (he : PathPositive extension)
    (hactive : ∃ θ ∈ extension, ¬ PureIndel θ) :
    nodeLabel trunk m < nodeLabel (trunk ++ extension) m := by
  revert ht he hactive
  induction extension generalizing trunk with
  | nil => intro ht he hactive; simpa using hactive
  | cons θ rest ih =>
      intro ht he hactive
      have hθ := he θ (by simp)
      have ht' := pathPositive_append trunk [θ] ht
        (pathPositive_cons θ [] hθ (by simp [PathPositive]))
      have hr : PathPositive rest := fun η hη => he η (by simp [hη])
      obtain ⟨η, hη, hnonpure⟩ := hactive
      rcases List.mem_cons.mp hη with hη | hη
      · subst η
        have hfirst := nodeLabel_step_lt_of_not_pure trunk θ m hm ht hθ hnonpure
        have hrest := nodeLabel_extension_le (trunk ++ [θ]) rest m hm ht' hr
        simpa [List.append_assoc] using lt_of_lt_of_le hfirst hrest
      · have hfirst := nodeLabel_step_le trunk θ m hm ht hθ
        have hrest := ih (trunk ++ [θ]) ht' hr ⟨η, hη, hnonpure⟩
        simpa [List.append_assoc] using lt_of_le_of_lt hfirst hrest

/-- Formal part of `lem:tree-lex`. -/
theorem nodeLabel_extension_eq_iff (trunk extension : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (he : PathPositive extension) :
    nodeLabel (trunk ++ extension) m = nodeLabel trunk m ↔ PurePath extension := by
  classical
  constructor
  · intro heq
    by_contra hp
    have hactive : ∃ θ ∈ extension, ¬ PureIndel θ := by
      by_contra noWitness
      apply hp
      intro θ hθ
      by_contra nonpure
      exact noWitness ⟨θ,hθ,nonpure⟩
    have hlt := nodeLabel_extension_lt trunk extension m hm ht he hactive
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hp
    rcases node_pure_extension trunk extension m hp with ⟨hM, hV⟩
    simp only [nodeLabel, hM, hV]

theorem pathSurvival_append (first second : List Parameters) :
    pathSurvival (first ++ second) = pathSurvival first * pathSurvival second := by
  induction first with
  | nil => simp [pathSurvival]
  | cons θ rest ih => simp only [List.cons_append, pathSurvival, ih]; ring

theorem pure_prefix_intercept (pure down : List Parameters) (hp : PurePath pure) :
    pathIntercept (pure ++ down) = pathIntercept down := by
  rw [pathIntercept_append, (pure_path_coefficients pure hp).2.1]
  ring

theorem pure_suffix_intercept (up pure : List Parameters) (hp : PurePath pure) :
    pathIntercept (up ++ pure) = pathIntercept up := by
  rw [pathIntercept_append, (pure_path_coefficients pure hp).1,
    (pure_path_coefficients pure hp).2.1]
  ring

/-- Different original branching points inside one pure-indel component
produce the same recovered ancestral label. The fork remains the original
fork below its actual branching point. -/
theorem pure_component_observed_label (trunk pure left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hp : PathPositive pure)
    (hl : PathPositive left) (hr : PathPositive right) (hpure : PurePath pure) :
    toLex (forkRelativeVariance (trunk ++ pure) left right m,
      forkAncestorMean (trunk ++ pure) left right m) = nodeLabel trunk m := by
  have htp := pathPositive_append trunk pure ht hp
  rw [fork_relative_variance_recovered _ _ _ _ hm htp hl hr,
    fork_ancestral_mean_recovered _ _ _ _ hm htp hl hr]
  rcases node_pure_extension trunk pure m hpure with ⟨hM, hV⟩
  simp only [hM, hV, nodeLabel]

theorem pure_component_observed_intercept (trunk pure left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hp : PathPositive pure)
    (hl : PathPositive left) (hr : PathPositive right) (hpure : PurePath pure) :
    forkIntercept (trunk ++ pure) left right m = pathIntercept (pure ++ left) := by
  rw [fork_intercept_recovered _ _ _ _ hm (pathPositive_append trunk pure ht hp) hl hr,
    pure_prefix_intercept pure left hpure]

theorem single_active_profiles (before after : List Parameters) (θ : Parameters)
    (hb : PurePath before) (ha : PurePath after) :
    pathGrowth (before ++ θ :: after) = growth θ ∧
      pathIntercept (before ++ θ :: after) = 1 - θ.survival ∧
      pathSurvival (before ++ θ :: after) = θ.survival := by
  have hbefore := pure_path_coefficients before hb
  have hafter := pure_path_coefficients after ha
  simp [pathGrowth_append, pathIntercept_append, pathSurvival_append,
    pathGrowth, pathIntercept, pathSurvival,
    hbefore.1, hbefore.2.1, hbefore.2.2, hafter.1, hafter.2.1, hafter.2.2]

theorem node_mean_append_path (trunk path : List Parameters) (m : ℕ) :
    nodeMean (trunk ++ path) m = pathGrowth path * nodeMean trunk m := by
  rw [node_mean_formula, node_mean_formula, pathGrowth_append]
  ring

/-- A surviving quotient edge may have pure-substitution segments on either
side. Its survival is still obtained from original-tree pair observations. Formal part of `prop:tree-edges`. -/
theorem observed_quotient_edge_survival
    (trunk before after down inside outside : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hb : PathPositive before)
    (ha : PathPositive after) (hd : PathPositive down) (hi : PathPositive inside)
    (ho : PathPositive outside) (hθ : θ.Positive)
    (hbPure : PurePath before) (haPure : PurePath after) :
    let bridge := before ++ θ :: after
    edgeSurvivalFromMoments
      (forkAncestorMean (trunk ++ bridge) down inside m)
      (forkMoment (trunk ++ bridge) down inside m lengthStat (fun _ => 1))
      (forkIntercept trunk (bridge ++ down) outside m)
      (forkIntercept (trunk ++ bridge) down inside m) = θ.survival := by
  dsimp only
  have hbridge := pathPositive_append before (θ :: after) hb
    (pathPositive_cons θ after hθ ha)
  have hupper := pathPositive_append (before ++ θ :: after) down hbridge hd
  have hlower := pathPositive_append trunk (before ++ θ :: after) ht hbridge
  rw [fork_ancestral_mean_recovered _ _ _ _ hm hlower hd hi, fork_left_length,
    fork_intercept_recovered _ _ _ _ hm ht hupper ho,
    fork_intercept_recovered _ _ _ _ hm hlower hd hi,
    pathIntercept_append, (single_active_profiles before after θ hbPure haPure).2.1]
  exact internal_survival_inverse _ _ _ _
    (ne_of_gt (nodeMean_pos _ _ hm hlower)) (ne_of_gt (pathGrowth_pos down hd))

/-- The insertion inverse uses that recovered survival, so all numerical
inputs in this statement are original observed fork moments. Formal part of `prop:tree-edges`. -/
theorem observed_quotient_edge_insertion
    (trunk before after down inside outside : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hb : PathPositive before)
    (ha : PathPositive after) (hd : PathPositive down) (hi : PathPositive inside)
    (ho : PathPositive outside) (hθ : θ.Positive)
    (hbPure : PurePath before) (haPure : PurePath after) :
    let bridge := before ++ θ :: after
    edgeInsertionFromMoments
      (forkAncestorMean trunk (bridge ++ down) outside m)
      (forkAncestorMean (trunk ++ bridge) down inside m)
      (edgeSurvivalFromMoments
        (forkAncestorMean (trunk ++ bridge) down inside m)
        (forkMoment (trunk ++ bridge) down inside m lengthStat (fun _ => 1))
        (forkIntercept trunk (bridge ++ down) outside m)
        (forkIntercept (trunk ++ bridge) down inside m)) = θ.insertion := by
  dsimp only
  rw [observed_quotient_edge_survival trunk before after down inside outside θ m
    hm ht hb ha hd hi ho hθ hbPure haPure]
  have hbridge := pathPositive_append before (θ :: after) hb
    (pathPositive_cons θ after hθ ha)
  have hupper := pathPositive_append (before ++ θ :: after) down hbridge hd
  have hlower := pathPositive_append trunk (before ++ θ :: after) ht hbridge
  rw [fork_ancestral_mean_recovered _ _ _ _ hm ht hupper ho,
    fork_ancestral_mean_recovered _ _ _ _ hm hlower hd hi, node_mean_append_path,
    (single_active_profiles before after θ hbPure haPure).1]
  exact edge_insertion_inverse _ _ _ (ne_of_gt (nodeMean_pos _ _ hm ht))

theorem erasePure_cons (θ : Parameters) (rest : List Parameters) :
    erasePure (θ :: rest) =
      if PureIndel θ then erasePure rest else θ :: erasePure rest := by
  classical
  by_cases hθ : PureIndel θ <;> simp [erasePure, hθ]

/-- Erasure preserves all indel regressions and, crucially, the exact
survival factor in every original leaf-to-leaf path. Formal part of `prop:tree-metric`. -/
theorem erasePure_profiles (path : List Parameters) :
    pathGrowth (erasePure path) = pathGrowth path ∧
      pathIntercept (erasePure path) = pathIntercept path ∧
      pathSurvival (erasePure path) = pathSurvival path := by
  classical
  induction path with
  | nil => simp [erasePure, pathGrowth, pathIntercept, pathSurvival]
  | cons θ rest ih =>
      rw [erasePure_cons]
      by_cases hθ : PureIndel θ
      · rw [if_pos hθ]
        simp [pathGrowth, pathIntercept, pathSurvival, growth,
          hθ.1, hθ.2, ih.1, ih.2.1, ih.2.2]
      · rw [if_neg hθ]
        simp only [pathGrowth, pathIntercept, pathSurvival, ih.1, ih.2.1, ih.2.2,
          and_self]

/-- The moments on the numerator still come from the ORIGINAL tree. No
independence claim is made for a contracted pure-substitution component. -/
theorem quotient_pure_correlation_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    quotientPureCorrelation trunk left right m =
      pathCorrelation left * pathCorrelation right := by
  unfold quotientPureCorrelation
  rw [(erasePure_profiles left).2.2, (erasePure_profiles right).2.2]
  exact observed_pure_correlation trunk left right m hm ht hl hr

theorem quotient_substitution_distance_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    attenuationDistance (quotientPureCorrelation trunk left right m) =
      pathSubstitutionDistance left + pathSubstitutionDistance right := by
  unfold quotientPureCorrelation
  rw [(erasePure_profiles left).2.2, (erasePure_profiles right).2.2]
  exact observed_substitution_distance trunk left right m hm ht hl hr

/-- Formal part of `prop:tree-metric`. -/
theorem actual_tree_quotient_substitution_distance (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    attenuationDistance
      (substitutionProductFromMoments
        (ancestralMeanFromMoments
          (observedTreeMoment context left right m lengthStat (fun _ => 1))
          (observedTreeMoment context left right m (fun _ => 1) lengthStat)
          (observedTreeMoment context left right m lengthStat lengthStat)
          (observedTreeMoment context left right m signStat signStat)
          (observedTreeMoment context left right m pairStat pairStat))
        (observedTreeMoment context left right m signStat signStat)
        (pathSurvival (erasePure (tipPath left)) *
          pathSurvival (erasePure (tipPath right)))) =
      pathSubstitutionDistance (tipPath left) + pathSubstitutionDistance (tipPath right) := by
  rw [(erasePure_profiles (tipPath left)).2.2,
    (erasePure_profiles (tipPath right)).2.2]
  exact observed_tree_substitution_distance context left right htree m hm ht hl hr

end

end IndelMoments.Tree
