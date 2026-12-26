import RadialDistributions.Geometry

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace RadialDistributions

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem rebase_involutive (a : Option E) : Function.Involutive (rebase a) := by
  intro x
  cases a with
  | none => rfl
  | some i =>
      funext j
      by_cases hji : j = i <;> simp [rebase, hji]

def rebaseLinear (a : Option E) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := rebase a
  map_add' x y := by
    cases a with
    | none => rfl
    | some i =>
        funext j
        by_cases hji : j = i <;> simp [rebase, hji] <;> ring
  map_smul' c x := by
    cases a with
    | none => rfl
    | some i =>
        funext j
        by_cases hji : j = i <;> simp [rebase, hji] <;> ring

theorem rebase_abs_det (a : Option E) : |LinearMap.det (rebaseLinear a)| = 1 := by
  have hh : (rebaseLinear a).comp (rebaseLinear a) = LinearMap.id := by
    apply LinearMap.ext
    exact rebase_involutive a
  have hd := congrArg LinearMap.det hh
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have hs : |LinearMap.det (rebaseLinear a)| ^ 2 = 1 := by
    rw [sq_abs, pow_two]
    exact hd
  nlinarith [abs_nonneg (LinearMap.det (rebaseLinear a))]

theorem volume_rebase (a : Option E) (s : Set (E → ℝ)) :
    volume (rebase a '' s) = volume s := by
  change volume ((rebaseLinear a) '' s) = volume s
  rw [Measure.addHaar_image_linearMap volume, rebase_abs_det]
  simp

theorem rebase_cube_subset (a : Option E) (r : ℝ) (hr : 0 ≤ r)
    (x : E → ℝ) (hx : x ∈ closedCube r) : variation (rebase a x) ≤ r := by
  cases a with
  | none =>
      change spread (anchored x) ≤ r
      have h := spread_le_of_bounds (anchored x) 0 r
        (fun a => by
          cases a with
          | none => simp [anchored]
          | some i => exact (hx i).1)
        (fun a => by
          cases a with
          | none => exact hr
          | some i => exact (hx i).2)
      simpa using h
  | some i =>
      have h := spread_le_of_bounds (anchored (rebase (some i) x)) (-x i) (r - x i)
        (fun a => by
          cases a with
          | none => simpa [anchored] using neg_nonpos.mpr (hx i).1
          | some j =>
              by_cases hji : j = i
              · simp [anchored, rebase, hji]
              · simp only [anchored, rebase, if_neg hji]
                linarith [(hx j).1])
        (fun a => by
          cases a with
          | none => simpa [anchored] using sub_nonneg.mpr (hx i).2
          | some j =>
              by_cases hji : j = i
              · simp only [anchored, rebase, hji, if_true]
                linarith
              · simp only [anchored, rebase, if_neg hji]
                linarith [(hx j).2])
      change spread (anchored (rebase (some i) x)) ≤ r
      linarith

theorem variation_ball_covered (r : ℝ) (hr : 0 ≤ r) (x : E → ℝ)
    (hx : variation x ≤ r) :
    ∃ a : Option E, ∃ y ∈ closedCube r, rebase a y = x := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (anchored x)
  have hmin (b : Option E) : anchored x a ≤ anchored x b := by
    rw [← ha]
    exact Finset.inf'_le (anchored x) (Finset.mem_univ b)
  have hdiff (b : Option E) : anchored x b - anchored x a ≤ r :=
    (difference_le_spread (anchored x) b a).trans hx
  refine ⟨a, rebase a x, ?_, rebase_involutive a x⟩
  intro j
  cases a with
  | none =>
      simpa [anchored, rebase] using And.intro (hmin (some j)) (hdiff (some j))
  | some i =>
      by_cases hji : j = i
      · subst j
        have h0 := hmin none
        have h1 := hdiff none
        simp only [anchored] at h0 h1
        simpa [rebase] using And.intro (neg_nonneg.mpr h0) h1
      · have h0 := hmin (some j)
        have h1 := hdiff (some j)
        simp only [anchored] at h0 h1
        simpa [rebase, hji] using And.intro (sub_nonneg.mpr h0) h1

theorem rebase_unique_minimum (a : Option E) (r : ℝ)
    (x : E → ℝ) (hx : x ∈ openCube r) : UniqueMinimum (rebase a x) a := by
  intro b hba
  cases a with
  | none =>
      cases b with
      | none => exact (hba rfl).elim
      | some j => simpa [anchored, rebase] using (hx j).1
  | some i =>
      cases b with
      | none => simpa [anchored, rebase] using (hx i).1
      | some j =>
          have hji : j ≠ i := fun h => hba (congrArg some h)
          simp [anchored, rebase, hji]
          exact (hx j).1

theorem open_rebased_disjoint (r : ℝ) :
    Pairwise (fun a b : Option E => Disjoint (rebase a '' openCube r)
      (rebase b '' openCube r)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have ha := rebase_unique_minimum a r x hx b (Ne.symm hab)
  have hb := rebase_unique_minimum b r y hy a hab
  rw [hxy] at hb
  exact (lt_asymm ha hb)

theorem volume_closedCube (r : ℝ) :
    volume (closedCube (E := E) r) = (ENNReal.ofReal r) ^ Fintype.card E := by
  have heq : closedCube (E := E) r = Set.Icc (fun _ => 0) (fun _ => r) := by
    ext x
    simp only [closedCube, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [heq, Real.volume_Icc_pi]
  simp

theorem volume_openCube (r : ℝ) :
    volume (openCube (E := E) r) = (ENNReal.ofReal r) ^ Fintype.card E := by
  have heq : openCube (E := E) r = Set.pi Set.univ (fun _ => Set.Ioo 0 r) := by
    ext x
    simp [openCube, Set.mem_pi]
  rw [heq, Real.volume_pi_Ioo]
  simp

theorem measurable_rebased_openCube (a : Option E) (r : ℝ) :
    MeasurableSet (rebase a '' openCube r) := by
  have hpre : rebase a '' openCube r = rebase a ⁻¹' openCube r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, rebase_involutive a y] using hy
    · intro hx
      exact ⟨rebase a x, hx, rebase_involutive a x⟩
  rw [hpre]
  refine MeasurableSet.preimage (mβ := MeasurableSpace.pi) (f := rebase a) ?_ ?_
  · have heq : openCube (E := E) r = ⋂ i, {x : E → ℝ | 0 < x i ∧ x i < r} := by
      ext x
      simp [openCube]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    change MeasurableSet ((fun x : E → ℝ => x i) ⁻¹' Ioo 0 r)
    exact measurableSet_Ioo.preimage (measurable_pi_apply i)
  · exact (rebaseLinear a).continuous_of_finiteDimensional.measurable

theorem variation_ball_volume [Nonempty E] (r : ℝ) (hr : 0 ≤ r) :
    volume {x : E → ℝ | variation x ≤ r} =
      ((Fintype.card E : ℝ≥0∞) + 1) * (ENNReal.ofReal r) ^ Fintype.card E := by
  classical
  let C : Option E → Set (E → ℝ) := fun a => rebase a '' closedCube r
  let O : Option E → Set (E → ℝ) := fun a => rebase a '' openCube r
  have hc (a : Option E) : volume (C a) = (ENNReal.ofReal r) ^ Fintype.card E := by
    unfold C
    rw [volume_rebase, volume_closedCube]
  have ho (a : Option E) : volume (O a) = (ENNReal.ofReal r) ^ Fintype.card E := by
    unfold O
    rw [volume_rebase, volume_openCube]
  have hu : {x : E → ℝ | variation x ≤ r} ⊆ ⋃ a, C a := by
    intro x hx
    obtain ⟨a, y, hy, hxy⟩ := variation_ball_covered r hr x hx
    exact Set.mem_iUnion.mpr ⟨a, ⟨y, hy, hxy⟩⟩
  have hl : (⋃ a, O a) ⊆ {x : E → ℝ | variation x ≤ r} := by
    intro x hx
    obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    apply rebase_cube_subset a r hr y
    intro i
    exact ⟨(hy i).1.le, (hy i).2.le⟩
  apply le_antisymm
  · calc
      volume {x : E → ℝ | variation x ≤ r} ≤ volume (⋃ a, C a) := measure_mono hu
      _ ≤ ∑ a, volume (C a) := measure_iUnion_fintype_le volume C
      _ = _ := by simp [hc, Fintype.card_option, nsmul_eq_mul, Nat.cast_add]
  · have hsum := tsum_meas_le_meas_iUnion_of_disjoint (As := O) volume
        (fun a => measurable_rebased_openCube a r) (open_rebased_disjoint r)
    rw [tsum_fintype] at hsum
    calc
      ((Fintype.card E : ℝ≥0∞) + 1) * (ENNReal.ofReal r) ^ Fintype.card E =
          ∑ a, volume (O a) := by simp [ho, Fintype.card_option, nsmul_eq_mul, Nat.cast_add]
      _ ≤ volume (⋃ a, O a) := hsum
      _ ≤ volume {x : E → ℝ | variation x ≤ r} := measure_mono hl

end RadialDistributions
