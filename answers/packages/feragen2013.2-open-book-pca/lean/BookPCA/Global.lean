import BookPCA.Lines

noncomputable section
open scoped BigOperators
namespace BookPCA
variable {I K : Type*} [Fintype I] [DecidableEq K]

/-- A unit frame's line equation, without division or slope assumptions. -/
theorem frame_equation (q : Frame I) (hq : UnitFrame q) (i : I) :
    q.1.1 * (q.2.1 * q.1.1 - q.2.2 i * q.1.2) +
      q.1.2 * (q.2.1 * q.1.2 + q.2.2 i * q.1.1) = q.2.1 := by
  calc
    _ = (q.1.1 ^ 2 + q.1.2 ^ 2) * q.2.1 := by ring
    _ = _ := by rw [hq]; ring

/-- Every normalized line is horizontal, vertical, or crossing after possibly
swapping its two pages. The corresponding projections can only improve its fit. -/
theorem frame_to_model (D : Sample I K) (hD : Nonnegative D)
    (j k : K) (hjk : j ≠ k) (q : Frame I) (hq : UnitFrame q) :
    ∃ m : LineModel K, m.Valid ∧ m.loss D ≤ frameLoss D j k q := by
  let a := q.1.1
  let c := q.1.2
  let r := q.2.1
  let X : I → ℝ := fun i => r * a - q.2.2 i * c
  let Z : I → ℝ := fun i => r * c + q.2.2 i * a
  have heq : ∀ i, a * X i + c * Z i = r := frame_equation q hq
  by_cases ha : a = 0
  · have hz : ∀ i, Z i = r * c := by intro i; simp [Z, ha]
    by_cases hh : 0 ≤ r * c
    · refine ⟨.horizontal j (r * c), hh, ?_⟩
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hD.2 i)
      have hp := horizontal_projection D j k (r * c) hh i
      have hi := hp.2 (X i)
      rw [hp.1] at hi
      simpa only [← hz i] using hi
    · refine ⟨.horizontal k (-(r * c)), le_of_lt (neg_pos.mpr (lt_of_not_ge hh)), ?_⟩
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hD.2 i)
      have hp := horizontal_projection D k j (-(r * c)) (le_of_lt (neg_pos.mpr (lt_of_not_ge hh))) i
      calc
        _ = pairCost D k j (D.x i) (-(r * c)) i := hp.1.symm
        _ ≤ pairCost D k j (X i) (-(r * c)) i := hp.2 (X i)
        _ = pairCost D j k (X i) (Z i) i := by rw [← hz i, pairCost_swap D j k hjk]
  · by_cases hc : c = 0
    · have hx : ∀ i, X i = r * a := by intro i; simp [X, hc]
      refine ⟨.vertical j k (r * a), hjk, ?_⟩
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hD.2 i)
      have hi := (vertical_projection D j k (r * a) hD.1 i).2 (Z i)
      simpa only [← hx i] using hi
    · let b := r / a
      have hz (i : I) : Z i = (-a / c) * (X i - b) := by
        calc
          Z i = (r - a * X i) / c := (eq_div_iff hc).2 (by linarith [heq i])
          _ = _ := by
            dsimp [b]
            field_simp [ha, hc]
            <;> ring
      by_cases hs : 0 < -a / c
      · refine ⟨.crossing j k b (-a / c), ⟨hjk, hs⟩, ?_⟩
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hD.2 i)
        have hp := (crossing_projection D j k b (-a / c) hD.1 (le_of_lt hs) i).2 (X i - b)
        simpa only [add_sub_cancel, ← hz i] using hp
      · have hsne : -a / c ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
        have hs' : 0 < a / c := by
          have hn : -a / c = -(a / c) := by rw [neg_div]
          have := lt_of_le_of_ne (le_of_not_gt hs) hsne
          linarith
        have hz' (i : I) : -Z i = (a / c) * (X i - b) := by rw [hz]; ring
        refine ⟨.crossing k j b (a / c), ⟨Ne.symm hjk, hs'⟩, ?_⟩
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hD.2 i)
        have hp := (crossing_projection D k j b (a / c) hD.1 (le_of_lt hs') i).2 (X i - b)
        simpa only [add_sub_cancel, ← hz' i, pairCost_swap D j k hjk] using hp

/-- Attainment over all distinct page pairs, using the proved compactness bound. -/
theorem exists_global_frame [Fintype K] (D : Sample I K) (hw : ∀ i, 0 ≤ D.weight i)
    (i₀ : I) (hi : 0 < D.weight i₀) (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) :
    ∃ j k, j ≠ k ∧ ∃ q : Frame I, UnitFrame q ∧
      ∀ j' k' (q' : Frame I), j' ≠ k' → UnitFrame q' → frameLoss D j k q ≤ frameLoss D j' k' q' := by
  classical
  let pairs : Finset (K × K) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hne : pairs.Nonempty := ⟨(j₀, k₀), by simp [pairs, h₀]⟩
  let q (p : K × K) : Frame I := Classical.choose (exists_frame_minimum D p.1 p.2 hw i₀ hi)
  have hq (p : K × K) : UnitFrame (q p) ∧ ∀ q', UnitFrame q' →
      frameLoss D p.1 p.2 (q p) ≤ frameLoss D p.1 p.2 q' :=
    Classical.choose_spec (exists_frame_minimum D p.1 p.2 hw i₀ hi)
  obtain ⟨p, hp, hmin⟩ := pairs.exists_min_image (fun p => frameLoss D p.1 p.2 (q p)) hne
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, q p, (hq p).1, ?_⟩
  intro j' k' q' hne' hunit
  exact (hmin (j', k') (by simp [pairs, hne'])).trans ((hq (j', k')).2 q' hunit)

/-- Unrestricted affine-line PC1 attains its optimum in the stated book model. -/
theorem exists_optimal_model [Fintype K] (D : Sample I K) (hD : Nonnegative D)
    (i₀ : I) (hi : 0 < D.weight i₀) (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) :
    ∃ m : LineModel K, m.Valid ∧ ∀ (m' : LineModel K), m'.Valid → m.loss D ≤ m'.loss D := by
  obtain ⟨j, k, hjk, q, hq, hmin⟩ := exists_global_frame D hD.2 i₀ hi j₀ k₀ h₀
  obtain ⟨m, hm, hdown⟩ := frame_to_model D hD j k hjk q hq
  refine ⟨m, hm, ?_⟩
  intro m' hm'
  obtain ⟨j', k', hne', q', hq', he⟩ := model_to_frame D hD j₀ k₀ h₀ m' hm'
  exact hdown.trans ((hmin j' k' q' hne' hq').trans_eq he)

-- BEGIN GLOBAL CANDIDATE DEFINITIONS
noncomputable def candidateModels [Fintype K] (D : Sample I K) : Finset (LineModel K) := by
  classical
  let pairs : Finset (K × K) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let horizontal := Finset.univ.image (fun j : K => LineModel.horizontal j (bestHeight D j))
  let vertical := pairs.image (fun p => LineModel.vertical p.1 p.2 (bestIntercept D))
  let crossing := pairs.biUnion fun p => (Finset.univ : Finset (I → Side)).biUnion fun g =>
    if PageCompatible D p.1 p.2 g then (Finset.univ : Finset (Branch I)).biUnion fun br =>
      (branchProblem D p.1 p.2 g br).candidates.image fun s =>
        LineModel.crossing p.1 p.2 (branchIntercept D (moments D g) br s) s
    else ∅
  exact horizontal ∪ vertical ∪ crossing
-- END GLOBAL CANDIDATE DEFINITIONS

/-- Every candidate is an admissible metric line; extraneous branch stationary
points are harmless because their actual objective is compared. -/
theorem candidate_valid [Fintype K] (D : Sample I K) (m : LineModel K) (hm : m ∈ candidateModels D) : m.Valid := by
  classical
  simp only [candidateModels] at hm
  rcases Finset.mem_union.mp hm with hv | hc
  · rcases Finset.mem_union.mp hv with hh | hv
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
      exact le_max_right _ _
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hp).2
  · obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨g, _, hc⟩ := Finset.mem_biUnion.mp hc
    split_ifs at hc with hcompat
    · obtain ⟨br, _, hc⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hs).2.1⟩
    · simp at hc

/-- Main finite algorithm theorem. For positive total weight, one of finitely
many explicit horizontal, vertical, or algebraic branch candidates is globally
optimal over every free affine line in every distinct two-page plane. -/
theorem finite_global_optimum [Fintype K] (D : Sample I K) (hD : Nonnegative D)
    (hW : 0 < totalWeight D) (j₀ k₀ : K) (h₀ : j₀ ≠ k₀) :
    ∃ m ∈ candidateModels D, m.Valid ∧ ∀ (m' : LineModel K), m'.Valid → m.loss D ≤ m'.loss D := by
  classical
  have hex : ∃ i, 0 < D.weight i := by
    by_contra hn
    push_neg at hn
    have hsum : totalWeight D ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨i₀, hi⟩ := hex
  obtain ⟨m, hm, hmin⟩ := exists_optimal_model D hD i₀ hi j₀ k₀ h₀
  cases m with
  | horizontal j h =>
    let m' : LineModel K := .horizontal j (bestHeight D j)
    have hm' : m'.Valid := le_max_right _ _
    have hdown : m'.loss D ≤ horizontalLoss D j h := (exceptional_minima D j k₀ hW).1.2 h hm
    refine ⟨m', ?_, hm', fun n hn => hdown.trans (hmin n hn)⟩
    simp only [candidateModels, Finset.mem_union]
    exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  | vertical j k b =>
    let m' : LineModel K := .vertical j k (bestIntercept D)
    have hdown : m'.loss D ≤ verticalLoss D j k b := (exceptional_minima D j k hW).2 b
    refine ⟨m', ?_, hm, fun n hn => hdown.trans (hmin n hn)⟩
    simp only [candidateModels, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(j,k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩))
  | crossing j k b s =>
    obtain ⟨g, br, t, ht, hp, he⟩ := crossing_candidate_coverage D j k hD hW b s hm.2
      (fun b' s' hs' => hmin (.crossing j k b' s') ⟨hm.1, hs'⟩)
    let m' : LineModel K := .crossing j k (branchIntercept D (moments D g) br t) t
    have hm' : m'.Valid := ⟨hm.1, (Finset.mem_filter.mp ht).2.1⟩
    refine ⟨m', ?_, hm', ?_⟩
    · simp only [candidateModels, Finset.mem_union]
      apply Or.inr
      apply Finset.mem_biUnion.mpr
      refine ⟨(j,k), by simp [hm.1], ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨g, Finset.mem_univ g, ?_⟩
      rw [if_pos hp]
      apply Finset.mem_biUnion.mpr
      exact ⟨br, Finset.mem_univ br, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
    · intro n hn
      change crossingLoss D j k (branchIntercept D (moments D g) br t) t ≤ n.loss D
      rw [he]
      exact hmin n hn

/-- Zero total weight is completely degenerate: every line has value zero. -/
theorem zero_weight_loss (D : Sample I K) (hw : ∀ i, 0 ≤ D.weight i)
    (hW : totalWeight D = 0) (m : LineModel K) : m.loss D = 0 := by
  have hz : ∀ i, D.weight i = 0 := by
    intro i
    have hi : D.weight i ≤ totalWeight D :=
      Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
    exact le_antisymm (by simpa [hW] using hi) (hw i)
  cases m <;> simp [LineModel.loss, horizontalLoss, verticalLoss, crossingLoss, hz]

end BookPCA
end
