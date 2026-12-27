import RadialDistributions.Cubes

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace RadialDistributions

theorem measurable_chamber (d : ℕ) (r : ℝ) : MeasurableSet (chamber d r) := by
  have hm : MeasurableSet {x : Fin d → ℝ | Monotone x} := by
    have heq : {x : Fin d → ℝ | Monotone x} =
        ⋂ i, ⋂ j, {x : Fin d → ℝ | i ≤ j → x i ≤ x j} := by
      ext x
      simp [Monotone]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i ≤ j
    · simpa [hij] using measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [hij]
  have hc : MeasurableSet (closedCube (E := Fin d) r) := by
    have heq : closedCube (E := Fin d) r =
        ⋂ i, {x : Fin d → ℝ | 0 ≤ x i ∧ x i ≤ r} := by
      ext x
      simp [closedCube]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      (measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (measurable_pi_apply i) measurable_const))
  exact hm.inter hc

theorem ae_coordinates_injective (d : ℕ) :
    ∀ᵐ x : Fin d → ℝ ∂volume, Function.Injective x := by
  classical
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall (fun _ _ => hij)
  · let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => x i - x j
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }
    have hker : f.ker ≠ ⊤ := by
      intro htop
      have hx : Pi.single i (1 : ℝ) ∈ f.ker := by rw [htop]; trivial
      have heq : f (Pi.single i (1 : ℝ)) = 0 := hx
      simp [f, hij, Ne.symm hij] at heq
    have hnull : volume {x : Fin d → ℝ | x i = x j} = 0 := by
      have eq : {x : Fin d → ℝ | x i = x j} = (f.ker : Set (Fin d → ℝ)) := by
        ext x
        simp [f, sub_eq_zero]
      rw [eq]
      exact Measure.addHaar_submodule volume f.ker hker
    have hae := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hae] with x hx
    intro heq
    exact (hx heq).elim

/-- Ordered height coordinates occupy exactly 1/d! of the positive cube. -/
theorem chamber_volume (d : ℕ) (r : ℝ) :
    (d.factorial : ℝ≥0∞) * volume (chamber d r) =
      (ENNReal.ofReal r) ^ d := by
  classical
  let C : Equiv.Perm (Fin d) → Set (Fin d → ℝ) :=
    fun σ => {x | x ∘ σ ∈ chamber d r}
  have hp (σ : Equiv.Perm (Fin d)) :
      MeasurePreserving (fun x : Fin d → ℝ => x ∘ σ) volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm using 1
    funext x i
    change x (σ i) = (Equiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm) x i
    simp [Equiv.piCongrLeft_apply]
  have hc (σ : Equiv.Perm (Fin d)) : MeasurableSet (C σ) :=
    (measurable_chamber d r).preimage (hp σ).measurable
  have hv (σ : Equiv.Perm (Fin d)) : volume (C σ) = volume (chamber d r) := by
    have hh := congrArg (fun μ : Measure (Fin d → ℝ) => μ (chamber d r)) (hp σ).map_eq
    rw [Measure.map_apply (hp σ).measurable (measurable_chamber d r)] at hh
    exact hh
  have hcover : (⋃ σ, C σ) = closedCube r := by
    ext x
    constructor
    · intro hx
      obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hx
      intro i
      simpa [Function.comp_apply] using hσ.2 (σ.symm i)
    · intro hx
      refine Set.mem_iUnion.mpr ⟨Tuple.sort x, Tuple.monotone_sort x, ?_⟩
      intro i
      exact hx (Tuple.sort x i)
  have hdis : Pairwise (fun σ τ => AEDisjoint volume (C σ) (C τ)) := by
    intro σ τ hστ
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_coordinates_injective d] with x hx
    rintro ⟨hσ, hτ⟩
    have heq := Tuple.unique_monotone hσ.1 hτ.1
    apply hστ
    apply Equiv.ext
    intro i
    exact hx (congrFun heq i)
  have hsum := measure_iUnion₀ hdis (fun σ => (hc σ).nullMeasurableSet)
  rw [tsum_fintype, hcover, volume_closedCube] at hsum
  simpa [hv, Fintype.card_perm, nsmul_eq_mul] using hsum.symm

end RadialDistributions
