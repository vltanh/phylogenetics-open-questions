module

public import QuartetKmer.Main
public import QuartetKmer.AllKDerivatives
public import QuartetKmer.SmallFidelity

@[expose] public section

noncomputable section

namespace QuartetKmer

theorem starPoint_in_outerDomain {s : ℝ} (hs : 0 < s) {e : ℝ} (he : 0 < e) (he' : e < 1 / 4) :
    starPoint s e ∈ outerDomain := by
  change 0 < e ∧ e < 1 ∧ 0 < 2*e ∧ 2*e < 1 ∧
    0 < 3*e ∧ 3*e < 1 ∧ 0 < 4*e ∧ 4*e < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < s
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem mer_star_same_image (s : ℝ) (k : ℕ) (e : ℝ) :
    merChart12 k (starPoint s e) = merChart14 k (starPoint s e) := by
  ext i
  fin_cases i <;> simp [merChart12, merChart14, path12, path14, starPoint]

theorem exists_positive_population_quotients {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧ 4 * e < η ∧
      0 < quotientA (populationVectorAt s k e) ∧
      0 < quotientB (populationVectorAt s k e) - quotientA (populationVectorAt s k e) := by
  obtain ⟨e, he, he', hab, hbc⟩ :=
    exists_fidelity_below_of_deriv_pos (population_tangent s hs k hk)
      (population_tangent_pos s hs k hk) (min (1/4) (η/4)) (by positivity)
  have ⟨hu,hv⟩ := lt_min_iff.mp he'
  refine ⟨e, he, hu, by linarith, ?_, ?_⟩
  · dsimp [quotientA, populationVectorAt, starProducts]
    linarith
  · dsimp [quotientA, quotientB, populationVectorAt, starProducts]
    linarith

theorem thinBox_open (s δ η : ℝ) : IsOpen (thinBox s δ η) := by
  unfold thinBox
  simp only [Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) continuous_const

theorem narrowDomain_open (s δ η : ℝ) (up : Bool) : IsOpen (narrowDomain s δ η up) := by
  unfold narrowDomain
  rw [Set.ofPred_and, Set.ofPred_and]
  refine (show IsOpen {p | p ∈ positiveDomain} from positiveDomain_open).inter
    ((show IsOpen {p | p ∈ thinBox s δ η} from thinBox_open s δ η).inter ?_)
  cases up
  · exact isOpen_lt (continuous_apply _) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply _)

/-- Near every positive population cut, the split images overlap on an open set
with populations strictly below and above the cut and arbitrarily small
pendant fidelities and internal defects. -/
theorem band_overlap (k : ℕ) (hk : 2 ≤ k) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (merChart12 k '' narrowDomain s δ η false) ∩
        (merChart14 k '' narrowDomain s δ η true) := by
  obtain ⟨e, he, he', heη, ha, hd⟩ := exists_positive_population_quotients hs hη hk
  have hk0 : 0 < k := by omega
  let J := merEquiv12 hs hk0 he (ne_of_gt hd)
  let K := merEquiv14 hs hk0 he (ne_of_gt ha)
  have hJ : (J : E →L[ℝ] E) = (merJacobian12At s k e).toContinuousLinearMap := by
    ext v i
    rfl
  have hK : (K : E →L[ℝ] E) = (merJacobian14At s k e).toContinuousLinearMap := by
    ext v i
    rfl
  have hf : HasStrictFDerivAt (merChart12 k) (J : E →L[ℝ] E) (starPoint s e) := by
    rw [hJ]
    exact merChart12_hasStrictFDerivAt hs hk0 he
  have hg : HasStrictFDerivAt (merChart14 k) (K : E →L[ℝ] E) (starPoint s e) := by
    rw [hK]
    exact merChart14_hasStrictFDerivAt hs hk0 he
  obtain ⟨u, v, huv, hu4, hv4, hu5, hv5⟩ := opposite_population_velocities hs hk0 he ha hd
  have hv : J u = K v := huv
  let ell : E →L[ℝ] ℝ := ContinuousLinearMap.proj (4 : Fin 6)
  let t : E →L[ℝ] ℝ := ContinuousLinearMap.proj (5 : Fin 6)
  have hU := outerDomain_open.inter (thinBox_open s δ η)
  have hstar : starPoint s e ∈ outerDomain ∩ thinBox s δ η := by
    refine ⟨starPoint_in_outerDomain hs he he', ?_⟩
    simp [thinBox, starPoint, hη, hδ]
    exact ⟨by linarith, by linarith, by linarith, heη⟩
  obtain ⟨W, ho, hn, hw⟩ := overlap_two_constraints hf hg (mer_star_same_image s k e)
    ell ell (-t) t (J u)
    (by rw [J.symm_apply_apply]; exact hu4)
    (by rw [hv, K.symm_apply_apply]; exact hv4)
    (by rw [J.symm_apply_apply]; exact neg_pos.mpr hu5)
    (by rw [hv, K.symm_apply_apply]; exact hv5)
    hU hU hstar hstar
  refine ⟨W, ho, hn, ?_⟩
  intro y hy
  obtain ⟨⟨p, ⟨⟨hop,hbp⟩,hp4,hp5⟩,hpy⟩, ⟨q, ⟨⟨hoq,hbq⟩,hq4,hq5⟩,hqy⟩⟩ := hw hy
  refine ⟨⟨p, ⟨⟨hop,hp4⟩,hbp,?_⟩,hpy⟩, ⟨q, ⟨⟨hoq,hq4⟩,hbq,?_⟩,hqy⟩⟩
  · exact neg_lt_neg_iff.mp hp5
  · exact hq5

/-- Each fixed finite word length k≥2 has a nonempty open overlap between
different quartet topologies, inside the strictly positive parameter domain. -/
theorem all_k_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (merChart12 k '' positiveDomain) ∩
        (merChart14 k '' positiveDomain) := by
  obtain ⟨W, ho, hn, hw⟩ := band_overlap k hk 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  refine ⟨W, ho, hn, ?_⟩
  intro z hz
  obtain ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := hw hz
  exact ⟨⟨p, hp.1, hpz⟩, ⟨q, hq.1, hqz⟩⟩

theorem merChart12_continuousOn (k : ℕ) :
    ContinuousOn (merChart12 k) positiveDomain := by
  intro p hp
  rcases hp.1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hs⟩
  have hc : ContinuousAt (merChart12 k) p := by
    unfold merChart12 merSignal path12
    fun_prop (disch := positivity)
  exact hc.continuousWithinAt

/-- For each k≥2, an open set of parameters on split 12|34 has a competitor
on split 14|23 with every branch positive and finite. -/
theorem all_k_open_parameter_ambiguity (k : ℕ) (hk : 2 ≤ k) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, merChart14 k q = merChart12 k p := by
  obtain ⟨W, hWo, hWn, hW⟩ := all_k_open_overlap k hk
  exact exists_open_source_ambiguity positiveDomain_open
    (merChart12_continuousOn k) hWo hWn hW

/-- The source-model affine normalization is a homeomorphism, so it
preserves open ambiguity sets as well as equality of observations. -/
def merNormalizationHomeomorph (k : ℕ) : E ≃ₜ E where
  toEquiv :=
    { toFun := merNormalizedDistance k
      invFun := fun z i => (4 : ℝ)^k - 1 - (4 : ℝ)^k * z i
      left_inv := by
        intro z
        ext i
        have hn : (4 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [merNormalizedDistance]
        field_simp [hn]
        ring
      right_inv := by
        intro z
        ext i
        have hn : (4 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [merNormalizedDistance]
        field_simp [hn]
        ring }
  continuous_toFun := by unfold merNormalizedDistance; fun_prop
  continuous_invFun := by fun_prop

theorem mer_normalized_distance_eq_iff (k : ℕ) (a b : E) :
    merNormalizedDistance k a = merNormalizedDistance k b ↔ a = b := by
  constructor
  · intro h
    exact (merNormalizationHomeomorph k).injective h
  · rintro rfl
    rfl

/-- Normalized expected distances share the open overlap. -/
theorem all_k_distance_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => merNormalizedDistance k (merChart12 k p)) '' positiveDomain) ∩
        ((fun p => merNormalizedDistance k (merChart14 k p)) '' positiveDomain) := by
  obtain ⟨W, hWo, hWn, hW⟩ := all_k_open_overlap k hk
  refine ⟨merNormalizedDistance k '' W,
    (merNormalizationHomeomorph k).isOpenMap W hWo,
    hWn.image (merNormalizedDistance k), ?_⟩
  rintro z ⟨y, hy, hyz⟩
  obtain ⟨⟨p, hp, hpy⟩, ⟨q, hq, hqy⟩⟩ := hW hy
  constructor
  · exact ⟨p, hp, (congrArg (merNormalizedDistance k) hpy).trans hyz⟩
  · exact ⟨q, hq, (congrArg (merNormalizedDistance k) hqy).trans hyz⟩

theorem all_k_distance_collision (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      merNormalizedDistance k (merChart12 k p) =
        merNormalizedDistance k (merChart14 k q) := by
  obtain ⟨W, _, ⟨z, hz⟩, hW⟩ := all_k_distance_open_overlap k hk
  obtain ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := hW hz
  exact ⟨p, q, hp, hq, hpz.trans hqz.symm⟩

end QuartetKmer
