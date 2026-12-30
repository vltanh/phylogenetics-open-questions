module

public import Bicomb.LiftOrbit

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

/-- Every exchangeable direction of mass zero at a fixed size can be realized
locally by full-support sampling-consistent families. -/
theorem yule_perturbation (n : ℕ) (hn : 0 < n) (r : Law) (he : Exchangeable r)
    (hb : ∀ x : Labels, x.card = n → ∀ t, ¬ Binary x t → r x t = 0)
    (hz : ∀ x : Labels, x.card = n → mass r x (fun _ => True) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z| < δ → ∃ p : Law,
      ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ FullSupport p ∧
        ∀ x : Labels, x.card = n → ∀ t, p x t = yuleLaw x t + z * r x t := by
  obtain ⟨q,hq,h⟩ := Lift.fit he n hb
  have zero : Lift.unit q = 0 := by
    let x := Finset.range n
    have hx : x.card = n := Finset.card_range _
    have m := hz x hx
    rw [mass_as_sum (hb x hx)] at m
    rw [← hq.total_eq (Finset.card_pos.mp (hx.symm ▸ hn))]
    simp only [Lift.total,h x hx]
    simpa using m
  obtain ⟨δ,hd,pert⟩ := hq.perturb zero
  refine ⟨δ,hd,fun z hδ => ?_⟩
  obtain ⟨hp,he,hs,hf⟩ := pert z hδ
  refine ⟨_,hp,he,hs,hf,fun x hx t => ?_⟩
  rw [h x hx]

end Bicomb
