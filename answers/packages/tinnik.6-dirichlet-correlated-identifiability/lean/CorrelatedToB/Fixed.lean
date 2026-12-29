module

public import CorrelatedToB.Displayed

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}


open MeasureTheory

theorem fixed_comparison (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) (s r : QuartetTree X) (ht : Tested N s r)
    (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    volume {g | p (coordMetric N d ℓ g) r - p (coordMetric N d ℓ g) s = 0} = 0 := by
  obtain ⟨θ,hθ,he,hw⟩ := comparison_witness hN hb p hp s r ht ℓ hℓ
  have hf : AnalyticOnNhd ℝ (fun g : E → ℝ => (ℓ,g)) Set.univ :=
    analyticOnNhd_const.prod analyticOnNhd_id
  have ha := ((hp.analytic d r).sub (hp.analytic d s)).comp hf (Set.mapsTo_univ _ _)
  refine ha.volume_setOf_eq_zero ⟨θ.inheritance,?_⟩
  change p (coordMetric N d ℓ θ.inheritance) r - p (coordMetric N d ℓ θ.inheritance) s ≠ 0
  rw [← he,coordMetric_self hθ d]
  exact sub_ne_zero.mpr hw

/-- `thm:detection` Each positive length vector has a null exceptional set of inheritance coordinates. -/
theorem fixed_detection (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (p : CF E X) (hp : Family N p) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    volume (Slice N p ℓ d) = 0 := by
  let I := {i : QuartetTree X × QuartetTree X // Tested N i.1 i.2}
  refine measure_mono_null ?_ (measure_iUnion_null (ι := I) fun i =>
    fixed_comparison hN hb p hp i.1.1 i.1.2 i.2 ℓ hℓ d)
  rintro g ⟨hθ,hh⟩
  by_contra h
  let θ := coordMetric N d ℓ g
  have ok (s r : QuartetTree X) (ht : Tested N s r) : p θ r ≠ p θ s :=
    fun he => h (Set.mem_iUnion.mpr ⟨⟨(s,r),ht⟩,sub_eq_zero.mpr he⟩)
  refine hh ⟨fun s hs => ⟨fun r hr => ok s r ⟨hr,Or.inl hs⟩,hp.symmetry θ hθ s hs⟩,?_⟩
  intro q _ hq r hr s hs hn
  have hu := mem_treesOn.mp hs
  exact ok s r ⟨QuartetTree.mem_alternatives.mpr ⟨(mem_treesOn.mp hr).trans hu.symm,hn⟩,
    Or.inr (by rwa [hu])⟩

/-- `thm:reconstruction` Almost every valid inheritance coordinate gives population recovery at fixed lengths. -/
theorem fixed_recovery (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (p : CF E X) (hp : Family N p)
    (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    ∀ᵐ g : E → ℝ, N.IsMetric (coordMetric N d ℓ g) →
      ∀ δ, δ < 2 → ∀ M : TreeBuilder X, IsExactBuilder M →
        reconstruct (p (coordMetric N d ℓ g)) δ M = treeOfBlobs N := by
  rw [ae_iff]
  refine measure_mono_null ?_ (fixed_detection hN hb p hp ℓ hℓ d)
  intro g hn
  by_contra hn'
  exact hn fun hθ => reconstruct_detectable hN hX _ (by_contra fun hh => hn' ⟨hθ,hh⟩)

end CorrelatedToB
