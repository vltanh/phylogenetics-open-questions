module

public import SequenceQuartets.Emission

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_mean (h : Rates u v) (hp : ∀ d, 0 < θ d) (ht : ∑ d, θ d = 1)
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    markerMean N θ u v a b c = (1 + attenuation u v a b c * mass N θ a b c) / 2 := by
  have hh : ∑ y, markerLaw N θ u v y * raw u v y a b c =
      attenuation u v a b c * mass N θ a b c := by
    simp only [markerLaw, sum_mul, mass]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun d _ => ?_)
    simp only [mul_assoc]
    rw [← mul_sum, emission_identity u v d a b c hab hac hbc]
    split_ifs <;> ring
  unfold markerMean markerScore
  simp only [← mul_div_assoc,mul_add,mul_one,←sum_div,sum_add_distrib,hh,(marker_normalized h hp ht).2]

theorem marker_signal (h : Rates u v) (hp : ∀ d, 0 < θ d) (a b c : X) :
    0 < attenuation u v a b c * mass N θ a b c ↔ supports N {a,b} c := by
  have hpos (x : X) : 0 < 1 - u x - v x := by linarith [(h x).2.2]
  have ha : 0 < attenuation u v a b c := mul_pos (mul_pos (hpos a) (hpos b)) (hpos c)
  rw [mul_pos_iff_of_pos_left ha]
  unfold mass
  rw [sum_pos_iff_of_nonneg (fun d _ => ?_)]
  · constructor
    · rintro ⟨⟨d, z⟩, _, hz⟩
      exact ⟨d, z, by split at hz <;> simp_all⟩
    · rintro ⟨d, z, hz⟩
      exact ⟨(d,z), mem_univ _, by simpa only [ite_eq_left hz] using hp (d,z)⟩
  · split_ifs
    · exact (hp d).le
    · exact le_rfl

omit [IsProbabilityMeasure P] in
theorem marker_sampling (sample : MarkerSample P N θ u v Y) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    Sampling P w (markerData u v Y) (markerMean N θ u v) := by
  refine ⟨hw, hw1, fun i a b c => ?_, fun a b c => ?_,
    fun i a b c => ae_of_all _ (fun z => score_range sample.rates (Y i z) a b c),
    fun a b c => ?_⟩
  · exact (measurable_of_finite (fun y => markerScore u v y a b c)).comp (sample.measured i)
  · exact sample.independent.comp (fun _ y => markerScore u v y a b c)
      (fun _ => measurable_of_finite _)
  · unfold markerData markerMean
    simp_rw [sample.law _ (fun y => markerScore u v y a b c)]
    rw [← sum_mul, hw1, one_mul]

end SequenceQuartets
