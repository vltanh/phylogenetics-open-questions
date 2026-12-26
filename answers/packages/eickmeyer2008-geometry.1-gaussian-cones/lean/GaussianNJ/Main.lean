module

public import GaussianNJ.Defs

@[expose] public section

open MeasureTheory

namespace GaussianNJ

theorem qScore_apply {α : Type*} [Fintype α] (a b : α) (d : Distances α) :
    qScore a b d = ((Fintype.card α : ℝ) - 2) * d (a,b) -
      (∑ c, d (a,c)) - (∑ c, d (b,c)) := by
  simp [qScore, coordinate]

theorem reduce_apply {α : Type*} (a b : α) (d : Distances α)
    (u v : Reduced α a b) :
    reduce a b d (u,v) =
      match u,v with
      | none, none => 0
      | some c, some e => d (c.val,e.val)
      | some c, none | none, some c => (d (a,c.val) + d (b,c.val) - d (a,b)) / 2 := by
  cases u <;> cases v <;> simp [reduce, coordinate, div_eq_inv_mul]

theorem four_taxon_complement_tie (d : Distances (Fin 4))
    (hdiag : ∀ a, d (a,a) = 0) (hsym : ∀ a b, d (a,b) = d (b,a)) :
    qScore 0 1 d = qScore 2 3 d := by
  simp only [qScore_apply, Fintype.card_fin, Fin.sum_univ_four, hdiag]
  rw [hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2]
  ring

theorem choiceCell_exists_unique {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (score : ι → X →L[ℝ] ℝ) (x : X) :
    ∃! i, x ∈ choiceCell score i := by
  classical
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun j => score j x)
    (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  let mins := Finset.univ.filter (fun j => score j x = score i x)
  have hne : mins.Nonempty := ⟨i, by simp [mins]⟩
  let k := mins.min' hne
  have hk : score k x = score i x := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hkle (j : ι) : score k x ≤ score j x := by
    rw [hk]
    exact hmin j (Finset.mem_univ _)
  have hkl (j : ι) (hj : j < k) : score k x < score j x := by
    apply lt_of_le_of_ne (hkle j)
    intro he
    have hjmin : j ∈ mins := by simp [mins, ← hk, he]
    exact (not_le_of_gt hj) (Finset.min'_le _ _ hjmin)
  refine ⟨k, ⟨hkle,hkl⟩, ?_⟩
  intro j hj
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact (not_lt_of_ge (hj.1 k) (hkl j hjk)).elim
  · rfl
  · exact (not_lt_of_ge (hkle j) (hj.2 k hkj)).elim

theorem choiceCell_pairwiseDisjoint {ι X : Type*} [LinearOrder ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (score : ι → X →L[ℝ] ℝ) :
    Pairwise (fun i j => Disjoint (choiceCell score i) (choiceCell score j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi.1 j)) (hj.2 i h)
  · exact (not_lt_of_ge (hj.1 i)) (hi.2 j h)

theorem choiceCell_measurable {ι X : Type*} [Countable ι] [LinearOrder ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (score : ι → X →L[ℝ] ℝ) (i : ι) : MeasurableSet (choiceCell score i) := by
  unfold choiceCell
  have h1 : MeasurableSet (⋂ j, {x | score i x ≤ score j x}) :=
    MeasurableSet.iInter fun j => (isClosed_le (score i).continuous (score j).continuous).measurableSet
  have h2 : MeasurableSet (⋂ j, {x | j < i → score i x < score j x}) := by
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j < i
    · simpa only [hj, true_implies] using
        (isOpen_lt (score i).continuous (score j).continuous).measurableSet
    · simp [hj]
  convert h1.inter h2 using 1
  ext x
  simp

theorem event_measurable {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [DecidableEq T]
    (tree : DecisionTree X T) (output : T) : MeasurableSet (event tree output) := by
  induction tree with
  | leaf label =>
      by_cases he : label = output <;> simp [event, he]
  | branch n hn score next ih =>
      rw [event]
      exact MeasurableSet.iUnion fun i => (choiceCell_measurable score i).inter (ih i)

theorem event_exists_unique {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [DecidableEq T] (tree : DecisionTree X T) (x : X) :
    ∃! output, x ∈ event tree output := by
  induction tree with
  | leaf label =>
    refine ⟨label, by simp [event], ?_⟩
    intro output ho
    by_contra hn
    simp [event, Ne.symm hn] at ho
  | branch n hn score next ih =>
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨i, hi, hchoose⟩ := choiceCell_exists_unique score x
    obtain ⟨output, ho, houtput⟩ := ih i
    refine ⟨output, ?_, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨i, hi, ho⟩
    · intro other hother
      change x ∈ ⋃ j, choiceCell score j ∩ event (next j) other at hother
      obtain ⟨j, hj, hother⟩ := Set.mem_iUnion.mp hother
      have he := hchoose j hj
      subst j
      exact houtput other hother


theorem history_probability {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [DecidableEq T]
    (tree : DecisionTree X T) (μ : Measure X) (prior : Set X) (hp : MeasurableSet prior)
    (output : T) :
    μ (prior ∩ event tree output) = historyMass μ tree prior output := by
  induction tree generalizing prior with
  | leaf label =>
      by_cases h : label = output <;> simp [event, historyMass, h]
  | branch n hn score next ih =>
      rw [event, historyMass, Set.inter_iUnion]
      simp_rw [← Set.inter_assoc]
      calc
        _ = ∑ i, μ ((prior ∩ choiceCell score i) ∩ event (next i) output) := by
          have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
              (fun i => (prior ∩ choiceCell score i) ∩ event (next i) output) := by
            intro i _ j _ hij
            have hsubset (k : Fin n) :
                (prior ∩ choiceCell score k) ∩ event (next k) output ⊆ choiceCell score k :=
              Set.inter_subset_left.trans Set.inter_subset_right
            exact (choiceCell_pairwiseDisjoint score hij).mono (hsubset i) (hsubset j)
          simpa using measure_biUnion_finset (μ := μ) hdisj
            (fun i _ => (hp.inter (choiceCell_measurable score i)).inter (event_measurable (next i) output))
        _ = _ := Finset.sum_congr rfl fun i _ => ih i _ (hp.inter (choiceCell_measurable score i))

open ProbabilityTheory

theorem gaussian_distinct_score_tie_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    (center : EuclideanSpace ℝ ι) (covariance : Matrix ι ι ℝ) (hpd : covariance.PosDef)
    (f g : EuclideanSpace ℝ ι →L[ℝ] ℝ) (hne : f ≠ g) :
    (multivariateGaussian center covariance) {x | f x = g x} = 0 := by
  let μ := multivariateGaussian center covariance
  let L := f - g
  obtain ⟨u, hu⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).surjective L
  have hu0 : u.ofLp ≠ 0 := by
    intro hz
    have h : u = 0 := by
      ext i
      exact congrFun hz i
    have hl : L = 0 := by simpa [h] using hu.symm
    exact (sub_ne_zero.mpr hne) hl
  have hL : (⇑L : EuclideanSpace ℝ ι → ℝ) = fun x => inner ℝ u x := by
    funext x
    rw [← hu, InnerProductSpace.toDual_apply_apply]
  have hv : 0 < Var[L; μ] := by
    rw [hL, ← covariance_self (L.continuous.measurable.aemeasurable.congr
      (Filter.Eventually.of_forall fun x => congrFun hL x)),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hpd.posSemidef]
    simpa using hpd.dotProduct_mulVec_pos hu0
  have hv' : (Var[L; μ]).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have ht : {x | f x = g x} = L ⁻¹' ({0} : Set ℝ) := by ext x; simp [L, sub_eq_zero]
  change μ {x | f x = g x} = 0
  rw [ht, ← Measure.map_apply_of_aemeasurable L.continuous.measurable.aemeasurable
    (measurableSet_singleton 0), IsGaussian.map_eq_gaussianReal]
  exact gaussianReal_absolutelyContinuous _ hv' (by simp)

theorem gaussian_strict_to_weak {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    [Countable ρ] [LinearOrder ρ] (center : EuclideanSpace ℝ ι) (covariance : Matrix ι ι ℝ)
    (hpd : covariance.PosDef) (scores : ρ → EuclideanSpace ℝ ι →L[ℝ] ℝ) (i : ρ)
    (h : ∀ j < i, scores i ≠ scores j) :
    choiceCell scores i =ᵐ[multivariateGaussian center covariance] {x | ∀ j, scores i x ≤ scores j x} := by
  have hties (j : ρ) : ∀ᵐ x ∂multivariateGaussian center covariance,
      j < i → scores i x ≠ scores j x := by
    by_cases hj : j < i
    · rw [ae_iff]
      simpa [hj] using gaussian_distinct_score_tie_null center covariance hpd _ _ (h j hj)
    · exact Filter.Eventually.of_forall fun _ hi => (hj hi).elim
  filter_upwards [ae_all_iff.mpr hties] with x hx
  change ((∀ j, scores i x ≤ scores j x) ∧ (∀ j, j < i → scores i x < scores j x)) ↔
    (∀ j, scores i x ≤ scores j x)
  exact ⟨And.left, fun hmin => ⟨hmin, fun j hj => lt_of_le_of_ne (hmin j) (hx j hj)⟩⟩

end GaussianNJ
