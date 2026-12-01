import Pauplin.Defs

namespace Pauplin
open scoped BigOperators
open Module

section Linear
variable {E S I : Type*} [Fintype E] [Fintype S] [Fintype I]
variable (M : (E → ℝ) →ₗ[ℝ] (S → ℝ))
variable (B : (E → ℝ) →ₗ[ℝ] (I → ℝ))

/-- Paper Lemma 2.1, forward implication. -/
theorem rowSums_constraint (R : S → E → ℝ) (hR : RightInverse M R) :
    M (rowSums R) = (fun _ => 1) := by
  classical
  unfold RightInverse at hR
  ext s
  simp only [rowSums, map_sum, Finset.sum_apply]
  simp [hR]

/-- Paper Lemma 2.1, constructive converse. -/
theorem correctedInverse_spec (R : S → E → ℝ) (hR : RightInverse M R)
    (t : E → ℝ) (ht : M t = (fun _ => 1)) (j : S) :
    RightInverse M (correctedInverse R t j) ∧
      rowSums (correctedInverse R t j) = t := by
  classical
  unfold RightInverse at hR
  have hz : M (t - rowSums R) = 0 := by
    rw [map_sub, ht, rowSums_constraint M R hR, sub_self]
  constructor
  · intro s
    by_cases hs : s = j
    · simp [correctedInverse, hs, hz, hR]
    · simp [correctedInverse, hs, hR]
  · simp [rowSums, correctedInverse, Finset.sum_add_distrib]

/-- All attainable indices, not merely an inclusion. -/
theorem attainable_iff [Nonempty S] (R0 : S → E → ℝ) (hR0 : RightInverse M R0)
    (g : I → ℝ) :
    (∃ R, RightInverse M R ∧ B (rowSums R) = g) ↔
      ∃ t, M t = (fun _ => 1) ∧ B t = g := by
  classical
  constructor
  · rintro ⟨R,hR,hg⟩
    exact ⟨rowSums R, rowSums_constraint M R hR, hg⟩
  · rintro ⟨t,ht,hg⟩
    obtain ⟨j⟩ := ‹Nonempty S›
    obtain ⟨hr,hs⟩ := correctedInverse_spec M R0 hR0 t ht j
    exact ⟨correctedInverse R0 t j, hr, by simpa [hs] using hg⟩

/-- The attainable image is a translate of B(ker M). -/
theorem image_translate (t0 : E → ℝ) (ht0 : M t0 = (fun _ => 1))
    (g : I → ℝ) :
    (∃ t, M t = (fun _ => 1) ∧ B t = g) ↔
      g - B t0 ∈ M.ker.map B := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t-t0, by simp [LinearMap.mem_ker, ht, ht0], by simp⟩
  · rintro ⟨u,hu,hg⟩
    refine ⟨t0+u, ?_, ?_⟩
    · rw [map_add, ht0, (LinearMap.mem_ker.mp hu), add_zero]
    · have : B u = g - B t0 := hg
      rw [map_add, this]; abel

/-- Rank-nullity in the form needed for both parameter counts. -/
theorem image_kernel_dimension {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (A : (E → ℝ) →ₗ[ℝ] V) (C : (E → ℝ) →ₗ[ℝ] W)
    (hker : C.ker ≤ A.ker) :
    finrank ℝ (A.ker.map C) = finrank ℝ C.range - finrank ℝ A.range := by
  have hA := A.finrank_range_add_finrank_ker
  have hC := C.finrank_range_add_finrank_ker
  have hres := (C.domRestrict A.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hres
  have heq := (Submodule.comapSubtypeEquivOfLe hker).finrank_eq
  rw [heq] at hres
  omega

/-- Classical finite averaging: positive simultaneously at every unforced coordinate. -/
theorem strict_feasible_exists (hfeas : ∃ t, Feasible M B t) :
    ∃ t, Feasible M B t ∧ ∀ i, ¬ForcedZero M B i → 0 < B t i := by
  classical
  have aux : ∀ s : Finset I, ∃ t, Feasible M B t ∧
      ∀ i ∈ s, ¬ForcedZero M B i → 0 < B t i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨t,ht⟩ := hfeas
      exact ⟨t,ht,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t,ht,hpos⟩ := ih
      by_cases hz : ForcedZero M B i
      · refine ⟨t,ht,?_⟩
        intro j hj hnj
        rcases Finset.mem_insert.mp hj with hji|hj
        · subst j; exact False.elim (hnj hz)
        · exact hpos j hj hnj
      · have hw : ∃ u, Feasible M B u ∧ B u i ≠ 0 := by
          simpa [ForcedZero, not_forall, not_imp] using hz
        obtain ⟨u,hu,hui⟩ := hw
        have hui' : 0 < B u i := lt_of_le_of_ne (hu.2 i) (Ne.symm hui)
        let v := (1/2 : ℝ) • (t+u)
        have hMv : M v = (fun _ => 1) := by
          ext j; simp [v,ht.1,hu.1]; ring
        have hBv (j : I) : B v j = (B t j + B u j)/2 := by
          simp [v]; ring
        refine ⟨v,⟨hMv,?_⟩,?_⟩
        · intro j; rw [hBv]
          have := ht.2 j
          have := hu.2 j
          positivity
        · intro j hj hnj
          rw [hBv]
          rcases Finset.mem_insert.mp hj with hji|hj
          · subst j; have := ht.2 i; linarith
          · have := hpos j hj hnj
            have := hu.2 j; linarith
  obtain ⟨t,ht,hpos⟩ := aux Finset.univ
  exact ⟨t,ht,fun i => hpos i (Finset.mem_univ i)⟩

/-- A finite nonnegative vector admits a small step in any direction vanishing at its zeros. -/
theorem small_positive_step (g d : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hz : ∀ i, g i = 0 → d i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 ≤ g i + ε * d i := by
  classical
  have aux : ∀ s : Finset I, ∃ ε : ℝ, 0 < ε ∧
      ∀ i ∈ s, 0 ≤ g i + ε * d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε,hε,hgood⟩ := ih
      by_cases hgi : g i = 0
      · refine ⟨ε,hε,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji|hj
        · subst j; simp [hgi,hz i hgi]
        · exact hgood j hj
      · have hgi' : 0 < g i := lt_of_le_of_ne (hg i) (Ne.symm hgi)
        let δ := min ε (g i / (|d i|+1))
        have hdpos : 0 < |d i|+1 := by positivity
        have hδpos : 0 < δ := lt_min hε (div_pos hgi' hdpos)
        have hδε : δ ≤ ε := min_le_left _ _
        have hδbound : δ * (|d i|+1) ≤ g i :=
          (le_div_iff₀ hdpos).mp (min_le_right _ _)
        refine ⟨δ,hδpos,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji|hj
        · subst j
          have habs := neg_abs_le (d i)
          nlinarith
        · have hjold := hgood j hj
          by_cases hdj : 0 ≤ d j
          · have := hg j
            positivity
          · have : d j < 0 := lt_of_not_ge hdj
            nlinarith
  obtain ⟨ε,hε,hgood⟩ := aux Finset.univ
  exact ⟨ε,hε,fun i => hgood i (Finset.mem_univ i)⟩

/-- The direction of the nonnegative image is determined exactly by its forced zeros. -/
theorem feasibleDirections_eq (hfeas : ∃ t, Feasible M B t) :
    feasibleDirections M B = (faceMap M B).ker.map B := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro g ⟨t,u,ht,hu,rfl⟩
    refine ⟨t-u,?_,by simp⟩
    apply LinearMap.mem_ker.mpr
    ext i
    · simp [faceMap,ht.1,hu.1]
    · have ht0 := i.property t ht
      have hu0 := i.property u hu
      simp [faceMap,forcedMap,ht0,hu0]
  · rintro g ⟨u,hu,rfl⟩
    obtain ⟨t,ht,hpos⟩ := strict_feasible_exists M B hfeas
    have hMu : M u = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hu)
    have hBu : ∀ i, ForcedZero M B i → B u i = 0 := by
      intro i hi
      exact congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hu)) ⟨i,hi⟩
    have hzero : ∀ i, B t i = 0 → B u i = 0 := by
      intro i hi
      by_cases hzi : ForcedZero M B i
      · exact hBu i hzi
      · exact False.elim ((ne_of_gt (hpos i hzi)) hi)
    obtain ⟨ε,hε,hgood⟩ := small_positive_step (B t) (B u) ht.2 hzero
    have hnew : Feasible M B (t+ε • u) := by
      constructor
      · simp [ht.1,hMu]
      · intro i; simpa using hgood i
    have hmem : B (t+ε • u) - B t ∈ feasibleDirections M B :=
      Submodule.subset_span ⟨t+ε • u,t,hnew,ht,rfl⟩
    have hmem' := (feasibleDirections M B).smul_mem ε⁻¹ hmem
    have heq : ε⁻¹ • (B (t+ε • u)-B t) = B u := by
      simp [smul_smul,ne_of_gt hε]
    simpa only [heq] using hmem'

/-- Paper Theorem 4.2: the exact nonnegative affine parameter count. -/
theorem nonnegative_dimension (hfeas : ∃ t, Feasible M B t)
    (hker : B.ker ≤ M.ker) :
    finrank ℝ (feasibleDirections M B) =
      finrank ℝ B.range - finrank ℝ (faceMap M B).range := by
  classical
  rw [feasibleDirections_eq M B hfeas]
  apply image_kernel_dimension
  intro u hu
  apply LinearMap.mem_ker.mpr
  have hMu := LinearMap.mem_ker.mp (hker hu)
  have hBu := LinearMap.mem_ker.mp hu
  ext i <;> simp [faceMap,forcedMap,hMu,hBu]

/-- A right inverse gives full row rank, including the exact finite rank. -/
theorem rightInverse_range_finrank (R : S → E → ℝ) (hR : RightInverse M R) :
    finrank ℝ M.range = Fintype.card S := by
  classical
  unfold RightInverse at hR
  have hs : Function.Surjective M := by
    intro v
    refine ⟨∑ s, v s • R s, ?_⟩
    ext j
    simp [hR, Pi.single_apply, mul_ite]
  rw [LinearMap.range_eq_top.mpr hs, finrank_top,
    Module.finrank_fintype_fun_eq_card]

/-- Paper Theorem 3.1, the full affine parameter count. -/
theorem full_dimension (R : S → E → ℝ) (hR : RightInverse M R)
    (hker : B.ker ≤ M.ker) :
    finrank ℝ (M.ker.map B) = finrank ℝ B.range - Fintype.card S := by
  rw [image_kernel_dimension M B hker, rightInverse_range_finrank M R hR]

end Linear
end Pauplin
