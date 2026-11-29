import QuartetKmer.Main
import QuartetKmer.AllKDerivatives
import QuartetKmer.SmallFidelity

/-!
# Open positive-interior ambiguity for every fixed k ≥ 2

The exact finite-k signal, its actual strict derivatives, the small-fidelity
ordering, and the local inverse criterion are connected here without assuming
any identifiability or overlap property. No Lean compilation has been run.
-/

noncomputable section

namespace QuartetKmer

theorem starAt_in_outerDomain {e : ℝ} (he : 0 < e) (he' : e < 1 / 4) :
    starAt e ∈ outerDomain := by
  change 0 < e ∧ e < 1 ∧ 0 < 2*e ∧ 2*e < 1 ∧
    0 < 3*e ∧ 3*e < 1 ∧ 0 < 4*e ∧ 4*e < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1
  repeat' constructor <;> linarith

theorem mer_star_same_image (k : ℕ) (e : ℝ) :
    merChart12 k (starAt e) = merChart14 k (starAt e) := by
  ext i
  fin_cases i <;> simp [merChart12, merChart14, path12, path14, starAt]

theorem exists_positive_population_quotients {k : ℕ} (hk : 2 ≤ k) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧
      0 < quotientA (populationVector k e) ∧
      0 < quotientB (populationVector k e) - quotientA (populationVector k e) := by
  obtain ⟨e, he, he', hab, hbc⟩ :=
    exists_small_fidelity_of_deriv_pos (populationRatio_hasDerivAt hk)
      (populationRatio_derivative_pos hk)
  refine ⟨e, he, he', ?_, ?_⟩
  · dsimp [quotientA, populationVector, starProducts]
    linarith
  · dsimp [quotientA, quotientB, populationVector, starProducts]
    linarith

/-- Each fixed finite word length k≥2 has a genuinely open overlap between
different quartet topologies, inside the strictly positive parameter domain. -/
theorem all_k_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (merChart12 k '' positiveDomain) ∩
        (merChart14 k '' positiveDomain) := by
  obtain ⟨e, he, he', ha, hd⟩ := exists_positive_population_quotients hk
  have hk0 : 0 < k := by omega
  let J := merEquiv12 hk0 he (ne_of_gt hd)
  let K := merEquiv14 hk0 he (ne_of_gt ha)
  have hJ : (J : E →L[ℝ] E) = (merJacobian12 k e).toContinuousLinearMap := by
    ext v i
    rfl
  have hK : (K : E →L[ℝ] E) = (merJacobian14 k e).toContinuousLinearMap := by
    ext v i
    rfl
  have hf : HasStrictFDerivAt (merChart12 k) (J : E →L[ℝ] E) (starAt e) := by
    rw [hJ]
    exact merChart12_hasStrictFDerivAt hk0 he
  have hg : HasStrictFDerivAt (merChart14 k) (K : E →L[ℝ] E) (starAt e) := by
    rw [hK]
    exact merChart14_hasStrictFDerivAt hk0 he
  let v := observationScale k e normalInward
  have hvJ : 0 < (ContinuousLinearMap.proj (4 : Fin 6)) (J.symm v) := by
    change 0 < ((merEquiv12 hk0 he (ne_of_gt hd)).symm
      (observationScale k e normalInward)) 4
    rw [mer_inverse12_inward]
    norm_num
  have hvK : 0 < (ContinuousLinearMap.proj (4 : Fin 6)) (K.symm v) := by
    change 0 < ((merEquiv14 hk0 he (ne_of_gt ha)).symm
      (observationScale k e normalInward)) 4
    rw [mer_inverse14_inward]
    exact div_pos hd ha
  have H := exists_open_overlap_of_inward_direction hf hg (mer_star_same_image k e)
    (ContinuousLinearMap.proj (4 : Fin 6)) (ContinuousLinearMap.proj (4 : Fin 6))
    v hvJ hvK outerDomain_open outerDomain_open
    (starAt_in_outerDomain he he') (starAt_in_outerDomain he he')
  simpa [positiveDomain, starAt] using H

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
        <;> ring
      right_inv := by
        intro z
        ext i
        have hn : (4 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [merNormalizedDistance]
        field_simp [hn]
        <;> ring }
  continuous_toFun := by unfold merNormalizedDistance; fun_prop
  continuous_invFun := by fun_prop

theorem mer_normalized_distance_eq_iff (k : ℕ) (a b : E) :
    merNormalizedDistance k a = merNormalizedDistance k b ↔ a = b := by
  constructor
  · intro h
    exact (merNormalizationHomeomorph k).injective h
  · rintro rfl
    rfl

/-- The open overlap holds for the actual normalized expected distances,
not merely for an auxiliary signal chart. -/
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
