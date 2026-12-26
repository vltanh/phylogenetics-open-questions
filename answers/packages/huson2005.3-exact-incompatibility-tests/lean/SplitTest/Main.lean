module

public import SplitTest.Defs

@[expose] public section

namespace SplitTest

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
variable (E : ι → ι → Prop)

theorem extend_compatible (hsymm : Symmetric E) (hirr : Irreflexive E)
    {S : Finset ι} (hS : Compatible E S) :
    ∃ T : Finset ι, S ⊆ T ∧ MaxCompatible E T := by
  classical
  let F := (Finset.univ : Finset ι).powerset.filter
    (fun T => S ⊆ T ∧ Compatible E T)
  have hF : F.Nonempty := ⟨S, by simp [F, hS]⟩
  obtain ⟨T, hT, hmax⟩ := F.exists_max_image Finset.card hF
  have hTC : Compatible E T := (Finset.mem_filter.mp hT).2.2
  refine ⟨T, (Finset.mem_filter.mp hT).2.1, hTC, ?_⟩
  intro v hv
  by_contra h
  have hno : ∀ u ∈ T, ¬ E u v := by simpa using h
  have hIns : Compatible E (insert v T) := by
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with hiv | hi
    · subst i
      rcases Finset.mem_insert.mp hj with hjv | hj
      · subst j
        exact hirr v hij
      · exact hno j hj (hsymm hij)
    · rcases Finset.mem_insert.mp hj with hjv | hj
      · subst j
        exact hno i hi hij
      · exact hTC i hi j hj hij
  have hInF : insert v T ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨((Finset.mem_filter.mp hT).2.1).trans (Finset.subset_insert _ _), hIns⟩
  have hcard := hmax (insert v T) hInF
  rw [Finset.card_insert_of_notMem hv] at hcard
  omega

theorem rejection_subset_outside (Z : ι → Ω → ℝ) (t θ : ι → ℝ)
    {S : Finset ι} (hS : Compatible E S) (hzero : ∀ i ∉ S, θ i = 0) :
    rejection E Z t θ ⊆ outsideEvent Z t S := by
  rintro ω ⟨i, j, hij, hi, hj⟩
  by_cases his : i ∈ S
  · have hjs : j ∉ S := fun hjs => hS i his j hjs hij
    exact ⟨j, hjs, by simpa [hzero j hjs] using hj⟩
  · exact ⟨i, his, by simpa [hzero i his] using hi⟩

theorem saturation_null {S : Finset ι} (hS : Compatible E S) (m : ℕ) :
    NullSignal E (saturation S m) := by
  refine ⟨?_, S, hS, ?_⟩
  · intro i
    simp only [saturation]
    split_ifs <;> positivity
  · intro i hi
    simp [saturation, hi]

theorem saturation_monotone (Z : ι → Ω → ℝ) (t : ι → ℝ) (S : Finset ι) :
    Monotone (fun m : ℕ => rejection E Z t (saturation S m)) := by
  intro m n hmn ω hω
  rcases hω with ⟨i, j, hij, hi, hj⟩
  have hpoint : ∀ v, saturation S m v ≤ saturation S n v := by
    intro v
    simp only [saturation]
    split_ifs
    · exact_mod_cast hmn
    · exact le_rfl
  exact ⟨i, j, hij, lt_of_lt_of_le hi (add_le_add_left (hpoint i) _),
    lt_of_lt_of_le hj (add_le_add_left (hpoint j) _)⟩

theorem saturation_union (Z : ι → Ω → ℝ) (t : ι → ℝ)
    {S : Finset ι} (hS : MaxCompatible E S) :
    (⋃ m : ℕ, rejection E Z t (saturation S m)) = outsideEvent Z t S := by
  ext ω
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    exact rejection_subset_outside E Z t (saturation S m) hS.1
      (by intro i hi; simp [saturation, hi]) hm
  · rintro ⟨j, hj, hZj⟩
    obtain ⟨i, hi, hij⟩ := hS.2 j hj
    obtain ⟨m, hm⟩ := exists_nat_gt (t i - Z i ω)
    apply Set.mem_iUnion.mpr
    refine ⟨m, i, j, hij, ?_, ?_⟩
    · simp only [saturation, ite_eq_left hi]
      linarith
    · simpa [saturation, hj] using hZj

/-- Theorem 1(a): the least-favourable sequence has the asserted supremum, for arbitrary noise. Formal part of `thm:general`. -/
theorem saturation_probability [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ) {S : Finset ι} (hS : MaxCompatible E S) :
    (⨆ m : ℕ, μ (rejection E Z t (saturation S m))) = μ (outsideEvent Z t S) := by
  rw [← (saturation_monotone E Z t S).measure_iUnion, saturation_union E Z t hS]

/-- Theorem 1(b): exact null envelope; no independence or Gaussian assumption is used. Formal part of `thm:general`. -/
theorem exact_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S}, μ (outsideEvent Z t S.val) := by
  apply le_antisymm
  · apply iSup_le
    intro θ
    obtain ⟨S, hS, hzero⟩ := θ.property.2
    obtain ⟨T, hST, hT⟩ := extend_compatible E hsymm hirr hS
    apply le_iSup_of_le (⟨T, hT⟩ : {S : Finset ι // MaxCompatible E S})
    apply measure_mono
    apply rejection_subset_outside E Z t θ.val hT.1
    intro i hi
    exact hzero i (fun his => hi (hST his))
  · apply iSup_le
    intro S
    rw [← saturation_probability E μ Z t S.property]
    apply iSup_le
    intro m
    exact le_iSup_of_le
      (⟨saturation S.val m, saturation_null E S.property.1 m⟩ :
        {θ : ι → ℝ // NullSignal E θ}) le_rfl

theorem outside_complement (Z : ι → Ω → ℝ) (t : ι → ℝ) (S : Finset ι) :
    outsideEvent Z t S = (⋂ i ∈ (Finset.univ \ S), {ω | Z i ω ≤ t i})ᶜ := by
  ext ω
  simp only [outsideEvent, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter,
    Finset.mem_sdiff, Finset.mem_univ, true_and, not_forall, not_le]
  tauto

/-- Theorem 2(a): the outside probability factors under actual independence of the noise. Formal part of `thm:independent`. -/
theorem independent_outside_probability [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ) (S : Finset ι)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    μ (outsideEvent Z t S) =
      1 - ∏ i ∈ (Finset.univ \ S), μ {ω | Z i ω ≤ t i} := by
  rw [outside_complement]
  have hm : MeasurableSet (⋂ i ∈ (Finset.univ \ S), {ω | Z i ω ≤ t i}) := by
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (hZ i) measurable_const
  rw [prob_compl_eq_one_sub hm]
  congr 1
  apply hind.meas_biInter
  intro i _
  exact ⟨Set.Iic (t i), measurableSet_Iic, rfl⟩

/-- Theorem 2(b): the full heterogeneous independent-coordinate calibration. Formal part of `thm:independent`. -/
theorem independent_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S},
        (1 - ∏ i ∈ (Finset.univ \ S.val), μ {ω | Z i ω ≤ t i}) := by
  rw [exact_null_envelope E μ Z t hsymm hirr]
  congr 1
  funext S
  exact independent_outside_probability μ Z t S.val hZ hind

/-- Corollary 3(a): for a common tail probability, the smallest maximal support is worst. Formal part of `cor:homogeneous`. -/
theorem uniform_null_envelope_max [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q) (hqone : q ≤ 1)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card ≤ k)
    (hatt : ∃ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  classical
  rw [independent_null_envelope E μ Z t hsymm hirr hZ hind]
  simp only [hq, Finset.prod_const]
  apply le_antisymm
  · apply iSup_le
    intro S
    exact tsub_le_tsub_left (pow_le_pow_of_le_one (show (0 : ℝ≥0∞) ≤ q from bot_le) hqone (hcard S)) 1
  · obtain ⟨S, hS⟩ := hatt
    apply le_iSup_of_le S
    rw [hS]

/-- Corollary 3(b): common tail probability and common maximal-support size. Formal part of `cor:homogeneous`. -/
theorem uniform_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  classical
  obtain ⟨S, _, hS⟩ := extend_compatible E hsymm hirr (S := ∅) (by simp [Compatible])
  letI : Nonempty {S : Finset ι // MaxCompatible E S} := ⟨⟨S, hS⟩⟩
  rw [independent_null_envelope E μ Z t hsymm hirr hZ hind]
  simp only [hq, Finset.prod_const, hcard, iSup_const]

/-- Proposition 4: a finite-amplitude incompatible pair gives a genuine power lower bound. Formal part of `prop:power`. -/
theorem pair_power_lower_bound [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t θ : ι → ℝ)
    (hind : iIndepFun Z μ) (hirr : Irreflexive E) {i j : ι} (hij : E i j) :
    μ {ω | t i - θ i < Z i ω} * μ {ω | t j - θ j < Z j ω} ≤
      μ (rejection E Z t θ) := by
  have hne : i ≠ j := by intro h; subst j; exact hirr i hij
  change μ (Z i ⁻¹' Set.Ioi (t i - θ i)) * μ (Z j ⁻¹' Set.Ioi (t j - θ j)) ≤ _
  rw [← (hind.indepFun hne).measure_inter_preimage_eq_mul
    (Set.Ioi (t i - θ i)) (Set.Ioi (t j - θ j)) measurableSet_Ioi measurableSet_Ioi]
  apply measure_mono
  rintro ω ⟨hi, hj⟩
  exact ⟨i, j, hij, by change t i - θ i < Z i ω at hi; linarith,
    by change t j - θ j < Z j ω at hj; linarith⟩

end SplitTest
