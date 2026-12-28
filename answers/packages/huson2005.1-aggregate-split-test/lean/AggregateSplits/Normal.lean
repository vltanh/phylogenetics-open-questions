module

public import AggregateSplits.Completion

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

instance standard_prob : IsProbabilityMeasure stdNormal := by
  unfold stdNormal
  infer_instance

instance standard_continuous : NullSingletonClass stdNormal :=
  nullSingletonClass_gaussianReal one_ne_zero

instance scores_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gaussianScores ι) := by
  unfold gaussianScores
  infer_instance

instance square_prob (q : ℕ) : IsProbabilityMeasure (chiSquare q) := by
  constructor
  unfold chiSquare
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

instance positive_prob (q : ℕ) : IsProbabilityMeasure (positiveSquareLaw q) := by
  constructor
  unfold positiveSquareLaw
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

theorem standardCDF_measure (t : ℝ) : normalCDF t = (gaussianReal 0 1).real (Set.Iic t) := rfl

theorem abs_normal {q : ℝ} (hq : 0 ≤ q) :
    (gaussianReal 0 1).real {x | |x| ≤ q} = 2 * normalCDF q - 1 := by
  let ν := gaussianReal 0 1
  have hn : ν.map (fun x => -x) = ν := by simp [ν, gaussianReal_map_neg]
  have hm : ν.real (Set.Iio (-q)) = 1 - normalCDF q := by
    rw [standardCDF_measure, ← probReal_univ (μ := ν),
      ← measureReal_compl (μ := ν) measurableSet_Iic, measureReal_def, measureReal_def]
    conv_rhs => rw [← hn, Measure.map_apply (by fun_prop) (measurableSet_Iic.compl)]
    have h : Set.Iio (-q) = (fun x : ℝ => -x) ⁻¹' (Set.Iic q)ᶜ := by
      ext x
      simp
    rw [h]
  have he : {x : ℝ | |x| ≤ q} = Set.Iic q \ Set.Iio (-q) := by
    ext x
    simp [abs_le, and_comm]
  rw [he, measureReal_sdiff (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr (by linarith)))
    measurableSet_Iio, hm, standardCDF_measure]
  ring

section
omit [DecidableEq E]

theorem iid (ι : Type*) [Fintype ι] :
    iIndepFun (fun e (z : ι → ℝ) => z e) (gaussianScores ι) :=
  iIndepFun_pi (μ := fun _ : ι => stdNormal) (X := fun _ => id) (fun _ => aemeasurable_id)

theorem coord (e : E) : MeasurePreserving (fun z : E → ℝ => z e) (gaussianScores E) stdNormal :=
  measurePreserving_eval (fun _ : E => stdNormal) e

theorem restrict_scores {ι : Type*} [Fintype ι] (g : ι → E) (hg : Function.Injective g) :
    MeasurePreserving (fun (z : E → ℝ) i => z (g i)) (gaussianScores E) (gaussianScores ι) := by
  refine ⟨by fun_prop, ?_⟩
  rw [((iid E).precomp hg).map_fun_eq_pi_map (fun i => (coord (g i)).measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (coord (g i)).map_eq)

theorem subset_law (S : Finset E) (f : ℝ → ℝ) (hf : Measurable f) :
    (gaussianScores E).map (fun z => ∑ e ∈ S, f (z e)) =
      (gaussianScores (Fin S.card)).map (fun z => ∑ e, f (z e)) := by
  let g := fun i : Fin S.card => (S.equivFin.symm i).val
  have h := restrict_scores g (Subtype.val_injective.comp S.equivFin.symm.injective)
  rw [← h.map_eq, Measure.map_map (by fun_prop) h.measurable]
  congr 1
  ext z
  exact (sum_coe_sort S (fun i => f (z i))).symm.trans
    (S.equivFin.symm.sum_comp fun i => f (z i.val)).symm

theorem rectangle (A : E → Set ℝ) :
    prob (gaussianScores E) {z | ∀ e, z e ∈ A e} = ∏ e, prob stdNormal (A e) := by
  have h : {z : E → ℝ | ∀ e, z e ∈ A e} = Set.univ.pi A := by
    ext z
    simp [Set.mem_pi]
  rw [h, prob, gaussianScores, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

end

theorem off_law (S : Finset E) :
    (gaussianScores E).map (fun z => offEnergy z S) =
      positiveSquareLaw (Fintype.card E - S.card) := by
  unfold offEnergy
  rw [subset_law _ w w_measurable, card_sdiff_of_subset (subset_univ _), card_univ]
  rfl

theorem gaussian_size (family : CompletionFamily E) (hne : family.Nonempty) (s : ℕ)
    (hu : UniformCard family s) (t : ℝ) :
    sSup {r | ∃ μ : E → ℝ, NullSignal family μ ∧
        prob (gaussianScores E) {z | t < aggregate family (fun e => μ e + z e)} = r} =
      prob (positiveSquareLaw (Fintype.card E - s)) (Set.Ioi t) := by
  rw [null_envelope _ hne (uniform_distinct family s hu)]
  have h (S : Finset E) (hs : S ∈ family) :
      prob (gaussianScores E) {z | t < offEnergy z S} =
      prob (positiveSquareLaw (Fintype.card E - s)) (Set.Ioi t) := by
    rw [prob, prob, ← hu _ hs, ← off_law S,
      Measure.map_apply (by unfold offEnergy; fun_prop) measurableSet_Ioi]
    rfl
  have hc : {r | ∃ S ∈ family, prob (gaussianScores E) {z | t < offEnergy z S} = r} =
      {prob (positiveSquareLaw (Fintype.card E - s)) (Set.Ioi t)} := by
    ext r
    constructor
    · rintro ⟨S, hs, rfl⟩
      exact h S hs
    · rintro (rfl : r = _)
      obtain ⟨S, hs⟩ := hne
      exact ⟨S, hs, h S hs⟩
  rw [hc, csSup_singleton]

end AggregateSplits
