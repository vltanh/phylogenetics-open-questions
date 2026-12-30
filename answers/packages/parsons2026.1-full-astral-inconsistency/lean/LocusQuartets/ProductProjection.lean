module

public import LocusQuartets.Defs

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Rates

open MeasureTheory ProbabilityTheory LocusQuartets.Frame

variable {Ω α ι : Type*} [MeasurableSpace Ω]

/-- Single-family probabilities within each proposal stratum yield the joint weight
observations on the independent product space. -/
theorem observations_product (p : Rates) (agg : Bool) (e : Pairs ι α)
    (B : Geometry.Topology α) (t : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Weights α) (K : Ω → ℕ) (hK : Measurable K)
    (hY : ∀ A C, Measurable fun ω => Y ω A C)
    (hrows : ∀ f : Frame α, e.Faces f → ∃ d, ∀ k (A : Set ℝ), MeasurableSet A →
      μ.real {ω | K ω = k ∧ f.weight (Y ω) - (cross f).weight (Y ω) ∈ A} =
        p.stratum t agg (e.view B f) d (A.indicator 1) k) :
    p.Observations agg e B t (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i ω => Y (ω i)) := by
  refine ⟨fun i A C => (hY A C).comp (measurable_pi_apply i),?_⟩
  intro f hf
  obtain ⟨d,hd⟩ := hrows f hf
  let X (ω : Ω) := f.weight (Y ω) - (cross f).weight (Y ω)
  have hx : Measurable X := (hY _ _).sub (hY _ _)
  refine ⟨d,fun i => hx.comp (measurable_pi_apply i),?_,?_⟩
  · intro i A hA
    let S (k : ℕ) := {ω | K ω = k ∧ X ω ∈ A}
    have hdj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
      fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (a.1.symm.trans b.1)
    have hm : ∀ k, MeasurableSet (S k) :=
      fun k => (hK (measurableSet_singleton k)).inter (hx hA)
    have he : X ⁻¹' A = ⋃ k, S k := by ext; simp [S]
    change ((Measure.infinitePi (fun _ : ℕ => μ))
      ((Function.eval i) ⁻¹' (X ⁻¹' A))).toReal = _
    rw [← Measure.map_apply (measurable_pi_apply i) (hx hA),
      Measure.infinitePi_map_eval, he, measure_iUnion hdj hm,
      ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ (S k))]
    exact tsum_congr fun k => hd k A hA
  · have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Ω) => X (ω i))
        (Measure.infinitePi (fun _ : ℕ => μ)) :=
      iIndepFun_infinitePi (X := fun _ => X) (fun _ => hx)
    exact fun _ _ h => hi.indepFun h

end LocusQuartets.Rates
