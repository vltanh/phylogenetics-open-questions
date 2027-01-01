module

public import CasterGTR.Population

/-! # Factorization of pair correlations for independent populations -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Wastral Phylogenetics Caster Finset
open Real (exp exp_pos exp_add)

namespace CasterGTR.Calibration.Mixed

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
  {ν : Measure Ω} {ρ : Ω → MSCRateField X} {m : Finset X → MeasurableSpace Ω}
  (σ : SpeciesTree X) {k : ℝ} {R : MSCRateField X}

theorem continuation_eq (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
    (k : ℝ) (x y : X) :
    continuation σ R k x (speciesHeight σ {x,y}) =
      travel σ R k x (speciesHeight σ {x,y}) (speciesHeight σ univ) ^ 2 *
        similarity σ R k x y := by
  unfold continuation similarity
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_expMeasure 1] with t ht
  simp only [max_eq_left ht, common, travel_eq σ hR, sq, ← exp_add]
  congr 1
  ring

theorem continuation_bounds (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
    (hk : 0 ≤ k) (x y : X) :
    0 < continuation σ R k x (speciesHeight σ {x,y}) ∧
      continuation σ R k x (speciesHeight σ {x,y}) ≤ 1 := by
  have hp : 0 < continuation σ R k x (speciesHeight σ {x,y}) := by
    rw [continuation_eq σ hR]
    exact mul_pos (pow_pos (exp_pos _) _) (similarity_pos σ hR hk x y)
  refine ⟨hp, ?_⟩
  rw [← abs_of_pos hp, ← Real.norm_eq_abs]
  let v := speciesHeight σ {x,y}
  have hb : ∀ᵐ t ∂expMeasure 1, ‖travel σ R k x v (v + max t 0) ^ 2‖ ≤ 1 := by
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (exp_pos _).le
      (travel_le σ hR hk x (le_add_of_nonneg_right (le_max_right _ _)))
  simpa [continuation, v] using norm_integral_le_of_norm_le_const hb

/-- Attenuation to the root of the species tree. -/
def leaf (ν : Measure Ω) (ρ : Ω → MSCRateField X) (k : ℝ) (x : X) :=
  ∫ ω, terminal σ (ρ ω) k x ∂ν

/-- Mean attenuation from a species divergence to the root. -/
def stem (ν : Measure Ω) (ρ : Ω → MSCRateField X) (k : ℝ) (x y : X) :=
  ∫ ω, travel σ (ρ ω) k x (speciesHeight σ {x,y}) (speciesHeight σ univ) ∂ν

def waitMean (ν : Measure Ω) (ρ : Ω → MSCRateField X) (k : ℝ) (x y : X) :=
  ∫ ω, continuation σ (ρ ω) k x (speciesHeight σ {x,y}) ∂ν

def signal (ν : Measure Ω) (ρ : Ω → MSCRateField X) (k : ℝ) (x y : X) :=
  waitMean σ ν ρ k x y / stem σ ν ρ k x y ^ 2

omit [Fintype X] [DecidableEq X] in
theorem mean_pos_of_bounded [IsProbabilityMeasure ν] {g : Ω → ℝ}
    (hm : Measurable g) (hb : ∀ ω, 0 < g ω ∧ g ω ≤ 1) : 0 < ∫ ω, g ω ∂ν := by
  have hs : Function.support g = Set.univ := Set.eq_univ_of_forall fun ω => (hb ω).1.ne'
  have hi : Integrable g ν := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_pos (hb ω).1]; exact (hb ω).2)
  exact (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ω => (hb ω).1.le) hi).mpr (by simp [hs])

variable (hρ : IsRateLaw ν ρ) (hi : Independent ν ρ m)
include hρ hi

theorem stem_pos (hk : 0 ≤ k) (x y : X) : 0 < stem σ ν ρ k x y := by
  have := hρ.probability
  exact mean_pos_of_bounded ((above_measurable σ hi k x y).mono (group_le hi _) le_rfl)
    (fun ω => ⟨exp_pos _, travel_le σ (individual hρ ω) hk x (root_ge σ x y)⟩)

theorem leaf_pos (hk : 0 ≤ k) (x : X) : 0 < leaf σ ν ρ k x := by
  simpa [stem, travel, height, leaf, terminal] using stem_pos σ hρ hi hk x x

theorem wait_pos (hk : 0 ≤ k) (x y : X) : 0 < waitMean σ ν ρ k x y := by
  have := hρ.probability
  exact mean_pos_of_bounded ((continuation_measurable σ hi k x y).mono (group_le hi _) le_rfl)
    (fun ω => continuation_bounds σ (individual hρ ω) hk x y)

theorem signal_pos (hk : 0 ≤ k) (x y : X) : 0 < signal σ ν ρ k x y :=
  div_pos (wait_pos σ hρ hi hk x y) (pow_pos (stem_pos σ hρ hi hk x y) _)

omit hi in
private theorem stem_path (k : ℝ) (x y : X) (ω : Ω) :
    travel σ (ρ ω) k x (speciesHeight σ {x,y}) (speciesHeight σ univ) =
      travel σ (ρ ω) k y (speciesHeight σ {y,x}) (speciesHeight σ univ) := by
  rw [pair_comm y x, travel_eq σ (individual hρ ω), travel_eq σ (individual hρ ω),
    height_diff σ (individual hρ ω) x y le_rfl (root_ge σ x y)]

omit hi in
theorem stem_symm (k : ℝ) (x y : X) : stem σ ν ρ k x y = stem σ ν ρ k y x :=
  integral_congr_ae (ae_of_all _ (stem_path σ hρ k x y))

omit hi in
theorem signal_symm (k : ℝ) (x y : X) : signal σ ν ρ k x y = signal σ ν ρ k y x := by
  rw [signal, signal, stem_symm σ hρ k x y]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [continuation_eq σ (individual hρ ω), continuation_eq σ (individual hρ ω),
    stem_path σ hρ, similarity_symm σ (individual hρ ω) k x y]

omit hi in
theorem signal_zero : signal σ ν ρ 0 = fun _ _ => 1 := by
  have := hρ.probability
  funext x y
  simp [signal, waitMean, stem, continuation, travel]

omit hρ hi [Fintype X] [DecidableEq X] in
theorem cut_disjoint (x y : X) : Disjoint (before x y) (above x y) :=
  Set.disjoint_left.mpr fun _ ha hb => ha.2 hb.2

/-- Independence at the cut gives a product of the two segment means. -/
theorem leaf_cut (k : ℝ) (x y : X) :
    leaf σ ν ρ k x =
      (∫ ω, travel σ (ρ ω) k x (speciesHeight σ {x}) (speciesHeight σ {x,y}) ∂ν) *
        stem σ ν ρ k x y := by
  have h := split_mean hi (cut_disjoint x y)
    (before_measurable σ hi k x y le_rfl (tip_le σ x y)) (above_measurable σ hi k x y)
  unfold stem
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← travel_add σ (individual hρ ω)]
  rfl

omit hρ hi in
private theorem two_sides (hi : Independent ν ρ m) (k : ℝ) (x y : X) :
    let v := speciesHeight σ {x,y}
    let A := fun a ω => travel σ (ρ ω) k a (speciesHeight σ {a}) v
    (∫ ω, A x ω * A y ω * continuation σ (ρ ω) k x v ∂ν) =
      (∫ ω, A x ω ∂ν) * (∫ ω, A y ω ∂ν) * waitMean σ ν ρ k x y := by
  have ha := before_measurable σ hi k x y le_rfl (tip_le σ x y)
  have hb := before_measurable σ hi k y x le_rfl (tip_le σ y x)
  rw [pair_comm y x] at hb
  have hd : Disjoint (before x y) (before y x) :=
    Set.disjoint_left.mpr fun _ h h' => h.2 h'.1
  have he : Disjoint (before x y ∪ before y x) (above x y) := by
    refine Set.disjoint_left.mpr ?_
    rintro D (h|h) h'
    · exact h.2 h'.2
    · exact h.2 h'.1
  have hp {S T : Set (Finset X)} (h : S ⊆ T) : group m S ≤ group m T :=
    iSup₂_le fun D hD => le_iSup₂ (f := fun D (_ : D ∈ T) => m D) D (h hD)
  have h₁ := ha.mono (hp (Set.subset_union_left (s := before x y) (t := before y x))) le_rfl
  have h₂ := hb.mono (hp (Set.subset_union_right (s := before x y) (t := before y x))) le_rfl
  dsimp only
  have e := split_mean hi he (h₁.mul h₂) (continuation_measurable σ hi k x y)
  simp only [Pi.mul_apply] at e
  rw [e, split_mean hi hd ha hb]
  rfl

/-- Paper `lem:factor`. -/
theorem factor (hk : 0 ≤ k) (x y : X) :
    (∫ ω, decay σ (ρ ω) k x y ∂ν) =
      leaf σ ν ρ k x * leaf σ ν ρ k y * signal σ ν ρ k x y := by
  rw [leaf_cut σ hρ hi k x y, leaf_cut σ hρ hi k y x, stem_symm σ hρ k y x, pair_comm y x, signal]
  have hp := stem_pos σ hρ hi hk x y
  refine Eq.trans ?_ (Eq.trans (two_sides σ hi k x y) ?_)
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [decay_factor σ (individual hρ ω), continuation_eq σ (individual hρ ω),
      sq]
    let v := speciesHeight σ {x,y}
    have h (a : X) : terminal σ (ρ ω) k a =
        travel σ (ρ ω) k a (speciesHeight σ {a}) v *
          travel σ (ρ ω) k a v (speciesHeight σ univ) :=
      travel_add σ (individual hρ ω) k a (speciesHeight σ {a}) v (speciesHeight σ univ)
    have he := stem_path σ hρ k y x ω
    rw [pair_comm y x] at he
    dsimp only [v] at h
    rw [h x, h y, he]
    ring
  · dsimp only
    field_simp

end CasterGTR.Calibration.Mixed
