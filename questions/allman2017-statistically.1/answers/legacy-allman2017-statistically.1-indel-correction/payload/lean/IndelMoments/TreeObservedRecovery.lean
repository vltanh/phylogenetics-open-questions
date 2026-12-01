import IndelMoments.TreeFork
import IndelMoments.TreeRecovery

namespace IndelMoments.Tree

noncomputable section

-- BEGIN OBSERVED TREE DEFINITIONS
/-- Inclusive insertion boundary; only survival and substitution correlation
must be strictly positive for the recovery denominators. -/
def Parameters.Positive (θ : Parameters) : Prop :=
  θ.Valid ∧ 0 < θ.survival ∧ 0 < θ.correlation

def PathPositive (path : List Parameters) : Prop :=
  ∀ θ ∈ path, θ.Positive

def forkRelativeVariance (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  normalizedLengthCovariance
    (forkMoment trunk left right m lengthStat (fun _ => 1))
    (forkMoment trunk left right m (fun _ => 1) lengthStat)
    (forkMoment trunk left right m lengthStat lengthStat)

def forkAncestorMean (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  ancestralMeanFromMoments
    (forkMoment trunk left right m lengthStat (fun _ => 1))
    (forkMoment trunk left right m (fun _ => 1) lengthStat)
    (forkMoment trunk left right m lengthStat lengthStat)
    (forkMoment trunk left right m signStat signStat)
    (forkMoment trunk left right m pairStat pairStat)

def forkIntercept (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  pathInterceptFromMoments
    (forkMoment trunk left right m lengthStat (fun _ => 1))
    (forkRelativeVariance trunk left right m)
    (forkMoment trunk left right m signStat signStat)
    (forkMoment trunk left right m mixedStat signStat)

def pathSurvival : List Parameters → ℝ
  | [] => 1
  | θ :: rest => θ.survival * pathSurvival rest

def pathCorrelation : List Parameters → ℝ
  | [] => 1
  | θ :: rest => θ.correlation * pathCorrelation rest

def pathSubstitutionDistance : List Parameters → ℝ
  | [] => 0
  | θ :: rest => attenuationDistance θ.correlation + pathSubstitutionDistance rest

def forkPureCorrelation (trunk left right : List Parameters) (m : ℕ) : ℝ :=
  substitutionProductFromMoments (forkAncestorMean trunk left right m)
    (forkMoment trunk left right m signStat signStat)
    (pathSurvival left * pathSurvival right)

/-- A moment of the actual joint distribution on all observed leaf strings. -/
def observedTreeMoment (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u) (m : ℕ)
    (f g : List Bool → ℝ) : ℝ :=
  mean (bind (uniformString m) (generate (plug context (.fork t u))))
    (fun observed =>
      let focused := focusValue context observed
      f (tipValue left focused.1) * g (tipValue right focused.2))
-- END OBSERVED TREE DEFINITIONS

theorem positive_growth (θ : Parameters) (hθ : θ.Positive) : 0 < growth θ := by
  rcases hθ with ⟨⟨hp, hp₁, hr, hr₁, hu, hu₁⟩, hp₀, hr₀⟩
  unfold growth
  linarith

theorem positive_attenuation (θ : Parameters) (hθ : θ.Positive) :
    0 < attenuation θ := mul_pos hθ.2.1 hθ.2.2

theorem pathPositive_cons (θ : Parameters) (rest : List Parameters)
    (hθ : θ.Positive) (hrest : PathPositive rest) : PathPositive (θ :: rest) := by
  intro η hη
  rcases List.mem_cons.mp hη with hη | hη
  · simpa only [hη] using hθ
  · exact hrest η hη

theorem pathPositive_append (first second : List Parameters)
    (hf : PathPositive first) (hs : PathPositive second) :
    PathPositive (first ++ second) := by
  intro θ hθ
  rcases List.mem_append.mp hθ with hθ | hθ
  · exact hf θ hθ
  · exact hs θ hθ

theorem pathGrowth_pos (path : List Parameters) (hp : PathPositive path) :
    0 < pathGrowth path := by
  revert hp
  induction path with
  | nil => intro hp; simp [pathGrowth]
  | cons θ rest ih =>
      intro hp
      exact mul_pos (positive_growth θ (hp θ (by simp)))
        (ih (fun η hη => hp η (by simp [hη])))

theorem pathAttenuation_pos (path : List Parameters) (hp : PathPositive path) :
    0 < pathAttenuation path := by
  revert hp
  induction path with
  | nil => intro hp; simp [pathAttenuation]
  | cons θ rest ih =>
      intro hp
      exact mul_pos (positive_attenuation θ (hp θ (by simp)))
        (ih (fun η hη => hp η (by simp [hη])))

theorem nodeMean_pos (trunk : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) : 0 < nodeMean trunk m := by
  rw [node_mean_formula]
  exact mul_pos (by exact_mod_cast hm) (pathGrowth_pos trunk ht)

/-- This inverse is evaluated on the literal emitted-string observations,
not on a separately postulated moment map. -/
theorem fork_relative_variance_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkRelativeVariance trunk left right m = nodeVariance trunk m / nodeMean trunk m ^ 2 := by
  unfold forkRelativeVariance
  rw [fork_left_length, fork_right_length, fork_length_moment]
  have h := normalized_length_covariance_inverse (nodeMean trunk m) (nodeVariance trunk m)
    (pathGrowth left) (pathGrowth right) (ne_of_gt (nodeMean_pos trunk m hm ht))
    (ne_of_gt (pathGrowth_pos left hl)) (ne_of_gt (pathGrowth_pos right hr))
  simpa only [nodeVariance, sub_add_cancel, mul_assoc, mul_comm, mul_left_comm] using h

theorem fork_ancestral_mean_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkAncestorMean trunk left right m = nodeMean trunk m := by
  unfold forkAncestorMean
  rw [fork_left_length, fork_right_length, fork_length_moment,
    fork_sign_moment, fork_pair_moment]
  have h := ancestral_mean_inverse (nodeMean trunk m) (nodeVariance trunk m)
    (pathGrowth left) (pathGrowth right) (pathAttenuation left) (pathAttenuation right)
    (ne_of_gt (nodeMean_pos trunk m hm ht))
    (ne_of_gt (pathGrowth_pos left hl)) (ne_of_gt (pathGrowth_pos right hr))
    (ne_of_gt (pathAttenuation_pos left hl)) (ne_of_gt (pathAttenuation_pos right hr))
  simpa only [nodeVariance, sub_add_cancel, mul_pow, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm] using h

theorem fork_intercept_recovered (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkIntercept trunk left right m = pathIntercept left := by
  unfold forkIntercept
  rw [fork_relative_variance_recovered trunk left right m hm ht hl hr,
    fork_left_length, fork_sign_moment, fork_mixed_moment]
  have h := path_intercept_inverse (nodeMean trunk m) (nodeVariance trunk m)
    (pathGrowth left) (pathAttenuation left) (pathAttenuation right) (pathIntercept left)
    (ne_of_gt (nodeMean_pos trunk m hm ht))
    (ne_of_gt (pathAttenuation_pos left hl)) (ne_of_gt (pathAttenuation_pos right hr))
  simpa only [nodeVariance, sub_add_cancel, mul_assoc, mul_comm, mul_left_comm] using h

/-- The fixed root length is recovered, although it is not supplied to the
numerical inverse and need not exceed one. -/
theorem root_length_recovered (left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (hl : PathPositive left) (hr : PathPositive right) :
    forkAncestorMean [] left right m = (m : ℝ) := by
  rw [fork_ancestral_mean_recovered [] left right m hm (by simp [PathPositive]) hl hr,
    node_mean_formula]
  simp [pathGrowth]

theorem node_relative_variance_strict (trunk : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hθ : θ.Positive)
    (hv : 0 < offspringVariance θ) :
    nodeVariance trunk m / nodeMean trunk m ^ 2 <
      nodeVariance (trunk ++ [θ]) m / nodeMean (trunk ++ [θ]) m ^ 2 := by
  rw [node_variance_step, node_mean_step]
  exact normalized_variance_strict _ _ _ _
    (nodeMean_pos trunk m hm ht) (positive_growth θ hθ) hv

theorem node_relative_variance_strict_extension
    (trunk extension : List Parameters) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive trunk) (he : PathPositive extension)
    (hv : ∀ θ ∈ extension, 0 < offspringVariance θ) (hne : extension ≠ []) :
    nodeVariance trunk m / nodeMean trunk m ^ 2 <
      nodeVariance (trunk ++ extension) m / nodeMean (trunk ++ extension) m ^ 2 := by
  revert ht he hv hne
  induction extension generalizing trunk with
  | nil => intro ht he hv hne; exact False.elim (hne rfl)
  | cons θ rest ih =>
      intro ht he hv hne
      have hθ := he θ (by simp)
      have hfirst := node_relative_variance_strict trunk θ m hm ht hθ (hv θ (by simp))
      by_cases hrest : rest = []
      · subst rest
        exact hfirst
      · have ht' : PathPositive (trunk ++ [θ]) := pathPositive_append trunk [θ] ht
          (pathPositive_cons θ [] hθ (by simp [PathPositive]))
        have hnext := ih (trunk ++ [θ]) ht'
          (fun η hη => he η (by simp [hη]))
          (fun η hη => hv η (by simp [hη])) hrest
        simpa [List.append_assoc] using lt_trans hfirst hnext

/-- A pendant survival probability is recovered directly from the mixed
moment intercept at its parent. -/
theorem observed_pendant_survival (trunk right : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hr : PathPositive right)
    (hθ : θ.Positive) :
    1 - forkIntercept trunk [θ] right m = θ.survival := by
  rw [fork_intercept_recovered trunk [θ] right m hm ht
    (pathPositive_cons θ [] hθ (by simp [PathPositive])) hr]
  simp [pathIntercept, pathGrowth]

theorem observed_pendant_insertion (trunk right : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hr : PathPositive right)
    (hθ : θ.Positive) :
    edgeInsertionFromMoments (forkAncestorMean trunk [θ] right m)
      (forkMoment trunk [θ] right m lengthStat (fun _ => 1))
      (1 - forkIntercept trunk [θ] right m) = θ.insertion := by
  have hsingle := pathPositive_cons θ [] hθ (by simp [PathPositive])
  rw [observed_pendant_survival _ _ _ _ hm ht hr hθ,
    fork_ancestral_mean_recovered _ _ _ _ hm ht hsingle hr, fork_left_length]
  simpa only [pathGrowth, mul_one] using
    edge_insertion_inverse (nodeMean trunk m) θ.survival θ.insertion
      (ne_of_gt (nodeMean_pos trunk m hm ht))

/-- The two actual fork observations use the same selected descendant below
the edge. Their intercept difference isolates that edge's survival. -/
theorem observed_internal_survival (trunk down inside outside : List Parameters)
    (θ : Parameters) (m : ℕ) (hm : 0 < m) (ht : PathPositive trunk)
    (hd : PathPositive down) (hi : PathPositive inside) (ho : PathPositive outside)
    (hθ : θ.Positive) :
    edgeSurvivalFromMoments
      (forkAncestorMean (trunk ++ [θ]) down inside m)
      (forkMoment (trunk ++ [θ]) down inside m lengthStat (fun _ => 1))
      (forkIntercept trunk (θ :: down) outside m)
      (forkIntercept (trunk ++ [θ]) down inside m) = θ.survival := by
  have hsingle : PathPositive [θ] := pathPositive_cons θ [] hθ (by simp [PathPositive])
  have htrunk := pathPositive_append trunk [θ] ht hsingle
  rw [fork_ancestral_mean_recovered _ _ _ _ hm htrunk hd hi, fork_left_length,
    fork_intercept_recovered _ _ _ _ hm ht (pathPositive_cons θ down hθ hd) ho,
    fork_intercept_recovered _ _ _ _ hm htrunk hd hi]
  exact internal_survival_inverse _ _ _ _
    (ne_of_gt (nodeMean_pos _ _ hm htrunk)) (ne_of_gt (pathGrowth_pos down hd))

theorem observed_internal_insertion (trunk down inside outside : List Parameters)
    (θ : Parameters) (m : ℕ) (hm : 0 < m) (ht : PathPositive trunk)
    (hd : PathPositive down) (hi : PathPositive inside) (ho : PathPositive outside)
    (hθ : θ.Positive) :
    edgeInsertionFromMoments
      (forkAncestorMean trunk (θ :: down) outside m)
      (forkAncestorMean (trunk ++ [θ]) down inside m) θ.survival = θ.insertion := by
  have hsingle : PathPositive [θ] := pathPositive_cons θ [] hθ (by simp [PathPositive])
  have htrunk := pathPositive_append trunk [θ] ht hsingle
  rw [fork_ancestral_mean_recovered _ _ _ _ hm ht (pathPositive_cons θ down hθ hd) ho,
    fork_ancestral_mean_recovered _ _ _ _ hm htrunk hd hi, node_mean_step]
  exact edge_insertion_inverse _ _ _ (ne_of_gt (nodeMean_pos _ _ hm ht))

theorem observed_internal_insertion_from_recovered_survival
    (trunk down inside outside : List Parameters) (θ : Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk) (hd : PathPositive down)
    (hi : PathPositive inside) (ho : PathPositive outside) (hθ : θ.Positive) :
    edgeInsertionFromMoments
      (forkAncestorMean trunk (θ :: down) outside m)
      (forkAncestorMean (trunk ++ [θ]) down inside m)
      (edgeSurvivalFromMoments
        (forkAncestorMean (trunk ++ [θ]) down inside m)
        (forkMoment (trunk ++ [θ]) down inside m lengthStat (fun _ => 1))
        (forkIntercept trunk (θ :: down) outside m)
        (forkIntercept (trunk ++ [θ]) down inside m)) = θ.insertion := by
  rw [observed_internal_survival _ _ _ _ _ _ hm ht hd hi ho hθ]
  exact observed_internal_insertion _ _ _ _ _ _ hm ht hd hi ho hθ

theorem pathSurvival_pos (path : List Parameters) (hp : PathPositive path) :
    0 < pathSurvival path := by
  revert hp
  induction path with
  | nil => intro hp; simp [pathSurvival]
  | cons θ rest ih =>
      intro hp
      exact mul_pos (hp θ (by simp)).2.1 (ih (fun η hη => hp η (by simp [hη])))

theorem pathCorrelation_pos (path : List Parameters) (hp : PathPositive path) :
    0 < pathCorrelation path := by
  revert hp
  induction path with
  | nil => intro hp; simp [pathCorrelation]
  | cons θ rest ih =>
      intro hp
      exact mul_pos (hp θ (by simp)).2.2 (ih (fun η hη => hp η (by simp [hη])))

theorem pathAttenuation_factor (path : List Parameters) :
    pathAttenuation path = pathSurvival path * pathCorrelation path := by
  induction path with
  | nil => simp [pathAttenuation, pathSurvival, pathCorrelation]
  | cons θ rest ih =>
      simp only [pathAttenuation, pathSurvival, pathCorrelation, attenuation, ih]
      ring

theorem observed_pure_correlation (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    forkPureCorrelation trunk left right m = pathCorrelation left * pathCorrelation right := by
  unfold forkPureCorrelation
  rw [fork_ancestral_mean_recovered _ _ _ _ hm ht hl hr, fork_sign_moment,
    pathAttenuation_factor, pathAttenuation_factor]
  have h := recovered_substitution_product (nodeMean trunk m)
    (pathSurvival left * pathSurvival right) (pathCorrelation left * pathCorrelation right)
    (ne_of_gt (nodeMean_pos trunk m hm ht))
    (ne_of_gt (mul_pos (pathSurvival_pos left hl) (pathSurvival_pos right hr)))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

theorem path_substitution_distance (path : List Parameters) (hp : PathPositive path) :
    attenuationDistance (pathCorrelation path) = pathSubstitutionDistance path := by
  revert hp
  induction path with
  | nil => intro hp; simp [pathCorrelation, pathSubstitutionDistance, attenuationDistance]
  | cons θ rest ih =>
      intro hp
      have hr : PathPositive rest := fun η hη => hp η (by simp [hη])
      simp only [pathCorrelation, pathSubstitutionDistance, attenuationDistance,
        Real.log_mul (ne_of_gt (hp θ (by simp)).2.2)
          (ne_of_gt (pathCorrelation_pos rest hr)), neg_add]
      exact congrArg (fun z => -Real.log θ.correlation + z) (ih hr)

/-- The corrected observable recovers the pure substitution path distance on
arbitrary composed branches; a degree-two root only splits the same path sum. -/
theorem observed_substitution_distance (trunk left right : List Parameters) (m : ℕ)
    (hm : 0 < m) (ht : PathPositive trunk)
    (hl : PathPositive left) (hr : PathPositive right) :
    attenuationDistance (forkPureCorrelation trunk left right m) =
      pathSubstitutionDistance left + pathSubstitutionDistance right := by
  rw [observed_pure_correlation _ _ _ _ hm ht hl hr]
  unfold attenuationDistance
  rw [Real.log_mul (ne_of_gt (pathCorrelation_pos left hl))
    (ne_of_gt (pathCorrelation_pos right hr)), neg_add]
  exact congrArg₂ (fun x y => x + y)
    (path_substitution_distance left hl) (path_substitution_distance right hr)

/-- Final actual-tree wrapper: no moment identity is a hypothesis. All unused
branches are marginalized from the generated joint probability law. -/
theorem observed_tree_relative_variance (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    normalizedLengthCovariance
      (observedTreeMoment context left right m lengthStat (fun _ => 1))
      (observedTreeMoment context left right m (fun _ => 1) lengthStat)
      (observedTreeMoment context left right m lengthStat lengthStat) =
      nodeVariance (contextPath context) m / nodeMean (contextPath context) m ^ 2 := by
  unfold observedTreeMoment
  simp only [tree_observed_fork_moment context left right htree m]
  exact fork_relative_variance_recovered _ _ _ _ hm ht hl hr

theorem observed_tree_ancestor_mean (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    ancestralMeanFromMoments
      (observedTreeMoment context left right m lengthStat (fun _ => 1))
      (observedTreeMoment context left right m (fun _ => 1) lengthStat)
      (observedTreeMoment context left right m lengthStat lengthStat)
      (observedTreeMoment context left right m signStat signStat)
      (observedTreeMoment context left right m pairStat pairStat) =
      nodeMean (contextPath context) m := by
  unfold observedTreeMoment
  simp only [tree_observed_fork_moment context left right htree m]
  exact fork_ancestral_mean_recovered _ _ _ _ hm ht hl hr

theorem observed_tree_path_intercept (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (htree : (plug context (.fork t u)).Valid) (m : ℕ) (hm : 0 < m)
    (ht : PathPositive (contextPath context))
    (hl : PathPositive (tipPath left)) (hr : PathPositive (tipPath right)) :
    pathInterceptFromMoments
      (observedTreeMoment context left right m lengthStat (fun _ => 1))
      (normalizedLengthCovariance
        (observedTreeMoment context left right m lengthStat (fun _ => 1))
        (observedTreeMoment context left right m (fun _ => 1) lengthStat)
        (observedTreeMoment context left right m lengthStat lengthStat))
      (observedTreeMoment context left right m signStat signStat)
      (observedTreeMoment context left right m mixedStat signStat) =
      pathIntercept (tipPath left) := by
  unfold observedTreeMoment
  simp only [tree_observed_fork_moment context left right htree m]
  exact fork_intercept_recovered _ _ _ _ hm ht hl hr

theorem observed_tree_substitution_distance (context : TreeContext) {t u : Evolution}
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
        (pathSurvival (tipPath left) * pathSurvival (tipPath right))) =
      pathSubstitutionDistance (tipPath left) + pathSubstitutionDistance (tipPath right) := by
  unfold observedTreeMoment
  simp only [tree_observed_fork_moment context left right htree m]
  exact observed_substitution_distance _ _ _ _ hm ht hl hr

end

end IndelMoments.Tree
