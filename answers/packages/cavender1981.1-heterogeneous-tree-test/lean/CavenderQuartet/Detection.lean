module
public import CavenderQuartet.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical

open Filter Topology

lemma openInterior {z : CycleParameters} (hz : interior z) :
    ∀ᶠ y in 𝓝 z, interior y := by
  apply eventually_all.mpr
  intro i
  exact (continuous_apply i).continuousAt.eventually (isOpen_Ioo.eventually_mem (hz i))

lemma contFormula : Continuous cycleMomentFormula := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cycleMomentFormula] <;> fun_prop

theorem detectable_witness :
    interior detectable ∧ score (moments (cycleLaw detectable)) =
      (7181104491 : ℝ) / 200000000000 ∧
      (1 / 30 : ℝ) < score (moments (cycleLaw detectable)) := by
  rw [cycle_moments]
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [detectable]
  · norm_num [cycleMomentFormula,detectable,score,max_def,min_def]

theorem detectable_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ detectable ∈ U ∧
      ∀ z ∈ U, interior z ∧ 0 < score (moments (cycleLaw z)) := by
  have pos : 0 < score (cycleMomentFormula detectable) := by
    rw [← cycle_moments,detectable_witness.2.1]
    norm_num
  have c : Continuous score := by unfold score; fun_prop
  have hs : ∀ᶠ z in 𝓝 detectable, 0 < score (cycleMomentFormula z) :=
    continuousAt_const.eventually_lt (c.comp contFormula).continuousAt pos
  obtain ⟨U,hU,hopen,hm⟩ := mem_nhds_iff.mp ((openInterior detectable_witness.1).and hs)
  refine ⟨U,hopen,hm,fun z hz => ?_⟩
  rw [cycle_moments]
  exact hU hz

end CavenderQuartet
