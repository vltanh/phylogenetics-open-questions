module

public import TemperingBarriers.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace TemperingBarriers

variable {I X : Type*}

theorem mem_allIn {A : Set X} {x : I → X} : x ∈ allIn A ↔ ∀ i, x i ∈ A := by
  simp [allIn, Set.mem_pi]

theorem mem_oneExit [DecidableEq I] {A C : Set X} {i : I} {x : I → X} :
    x ∈ oneExit A C i ↔ x i ∈ C ∧ ∀ j, j ≠ i → x j ∈ A := by
  simp only [oneExit, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h i
    · intro j hj
      simpa [hj] using h j
  · rintro ⟨hi, hrest⟩ j
    by_cases hj : j = i
    · simpa [hj] using hi
    · simpa [hj] using hrest j hj

/-- Permuting replicas cannot leave an all-in-one-basin configuration. -/
theorem permutation_preserves_allIn {A : Set X} {x y : I → X}
    (hx : x ∈ allIn A) (σ : Equiv.Perm I) (hy : ∀ i, y i = x (σ i)) :
    y ∈ allIn A := by
  apply mem_allIn.mpr
  intro i
  rw [hy i]
  exact mem_allIn.mp hx (σ i)

/-- First exits under local moves land in the one-intermediate-coordinate layer. -/
theorem replica_exit [DecidableEq I] {A C : Set X} {R : X → X → Prop}
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    {x y : I → X} (hxy : replicaStep R x y)
    (hx : x ∈ allIn A) (hy : y ∉ allIn A) : y ∈ exitLayer A C := by
  rcases hxy with ⟨σ, hσ⟩ | ⟨i, hi, hrest⟩
  · exact (hy (permutation_preserves_allIn hx σ hσ)).elim
  · have hnot : y i ∉ A := by
      intro hia
      apply hy
      apply mem_allIn.mpr
      intro j
      by_cases hji : j = i
      · simpa [hji] using hia
      · rw [hrest j hji]
        exact mem_allIn.mp hx j
    apply Set.mem_iUnion.mpr
    refine ⟨i, mem_oneExit.mpr ⟨hR _ (mem_allIn.mp hx i) _ hi hnot, ?_⟩⟩
    intro j hj
    rw [hrest j hj]
    exact mem_allIn.mp hx j

variable [Fintype I] [DecidableEq I] [MeasurableSpace X]

theorem measurable_allIn {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (allIn (I := I) A) := by
  exact MeasurableSet.univ_pi (fun _ => hA)

theorem measurable_oneExit {A C : Set X} (hA : MeasurableSet A)
    (hC : MeasurableSet C) (i : I) : MeasurableSet (oneExit A C i) := by
  apply MeasurableSet.univ_pi
  intro j
  split_ifs <;> assumption

theorem measurable_exitLayer {A C : Set X} (hA : MeasurableSet A)
    (hC : MeasurableSet C) : MeasurableSet (exitLayer (I := I) A C) := by
  exact MeasurableSet.iUnion (fun i => measurable_oneExit hA hC i)

theorem pi_rectangle_real (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    (S : I → Set X) :
    (Measure.pi ν).real (Set.univ.pi S) = ∏ i, (ν i).real (S i) := by
  simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]

/-- The product mass of the all-basin event is an actual product of basin masses. -/
theorem allIn_mass (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)] (A : Set X) :
    (Measure.pi ν).real (allIn A) = ∏ i, (ν i).real A := by
  exact pi_rectangle_real ν (fun _ => A)

theorem oneExit_mass_bound (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    {A C : Set X} {r : I → ℝ} (hr : ∀ i, (ν i).real C ≤ r i * (ν i).real A)
    (i : I) :
    (Measure.pi ν).real (oneExit A C i) ≤
      r i * (Measure.pi ν).real (allIn A) := by
  rw [allIn_mass, oneExit, pi_rectangle_real]
  calc
    (∏ j, (ν j).real (if j = i then C else A)) ≤
        ∏ j, (if j = i then r i else 1) * (ν j).real A := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact measureReal_nonneg
      · intro j _
        by_cases hj : j = i
        · simpa [hj] using hr i
        · simp [hj]
    _ = r i * ∏ j, (ν j).real A := by
      rw [Finset.prod_mul_distrib]
      simp

/-- No lower bound on the product basin mass is lost: the product cancels,
leaving a sum of the individual intermediate-to-basin ratios. -/
theorem exitLayer_mass_bound (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    {A C : Set X} {r : I → ℝ} (hr : ∀ i, (ν i).real C ≤ r i * (ν i).real A) :
    (Measure.pi ν).real (exitLayer A C) ≤
      (∑ i, r i) * (Measure.pi ν).real (allIn A) := by
  calc
    (Measure.pi ν).real (exitLayer A C) ≤
        ∑ i, (Measure.pi ν).real (oneExit A C i) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, r i * (Measure.pi ν).real (allIn A) := by
      exact Finset.sum_le_sum (fun i _ => oneExit_mass_bound ν hr i)
    _ = (∑ i, r i) * (Measure.pi ν).real (allIn A) := by
      rw [Finset.sum_mul]

/-- One of two disjoint topological basins has cold posterior mass at most one half. -/
theorem choose_cold_peak (ν : Measure X) [IsProbabilityMeasure ν]
    {A B : Set X} (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    ν.real A ≤ 1 / 2 ∨ ν.real B ≤ 1 / 2 := by
  have hsum := measureReal_union (μ := ν) hdisj hB
  have hle := measureReal_mono (μ := ν) (Set.subset_univ (A ∪ B))
  have htotal : ν.real Set.univ = 1 := by simp [Measure.real]
  rw [htotal, hsum] at hle
  by_cases h : ν.real A ≤ 1 / 2
  · exact Or.inl h
  · right
    linarith

end TemperingBarriers
