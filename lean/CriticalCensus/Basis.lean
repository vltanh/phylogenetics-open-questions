module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem lattice_frame {d k : ℕ} {S : Set (Fin d → ℤ)} (hk : 0 < k)
    (ha : ∀ a : Fin d, (fun i => if i = a then (k:ℤ) else 0) ∈ S) :
    ∃ L : Frame d, latticeFrame S L := by
  let f := (Int.castAddHom ℝ).compLeft (Fin d)
  let P := AddSubgroup.toIntSubmodule ((AddSubgroup.closure S).map f)
  have hsub : (P : Set (Vec d)) ⊆ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) := by
    rintro _ ⟨v, _, rfl⟩
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
    intro i
    rw [Pi.basisFun_repr]
    exact ⟨v i, rfl⟩
  have : DiscreteTopology P :=
    DiscreteTopology.of_subset ZSpan.discreteTopology_pi_basisFun hsub
  have : IsZLattice ℝ P := by
    constructor
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmul : (k : ℝ) • Pi.basisFun ℝ (Fin d) i ∈ P := by
      refine ⟨_, AddSubgroup.subset_closure (ha i), ?_⟩
      funext j
      simp [f, Pi.basisFun_apply, Pi.single_apply]
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hk.ne' : (k : ℝ) ≠ 0)).mp
      (Submodule.subset_span hmul)
  let b := IsZLattice.basis P
  let B := b.ofZLatticeBasis ℝ P
  have hspan : Submodule.span ℤ (Set.range B) = P := b.ofZLatticeBasis_span ℝ P
  refine ⟨B.equivFun, fun a => ?_⟩
  change a ∈ P ↔ _
  rw [← hspan, Module.Basis.mem_span_iff_repr_mem, Module.Basis.equivFun_apply]
  constructor
  · intro h
    choose u hu using h
    exact ⟨u, funext fun i => (hu i).symm⟩
  · rintro ⟨u, hu⟩ i
    exact ⟨u i, (congrFun hu i).symm⟩

end CriticalCensus
