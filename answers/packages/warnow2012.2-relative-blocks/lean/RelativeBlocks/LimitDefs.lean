module
public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocks

/-- Events whose complement probabilities tend to zero. -/
def highProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Filter (ℕ × Ω) where
  sets := {S | Tendsto (fun k : ℕ => μ.real {w | (k,w) ∉ S}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro A B ha hab
    exact squeeze_zero (fun _ => measureReal_nonneg) (fun k =>
      measureReal_mono (s₂ := {w | (k,w) ∉ A}) (fun _ h hw => h (hab hw))) ha
  inter_sets := by
    intro A B ha hb
    have ht := Tendsto.add ha hb
    rw [zero_add] at ht
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) ht
    refine (measureReal_mono ?_).trans (measureReal_union_le {w | (k,w) ∉ A} {w | (k,w) ∉ B})
    intro w h
    exact not_and_or.mp h

end RelativeBlocks
