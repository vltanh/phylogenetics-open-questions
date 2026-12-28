module

public import BoundaryTrees.SunResult

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

/-- `ex:five` The Kimura five-sunlet has a tree signal with both positive internal splits
yet neither displayed tree can realize it. -/
theorem Proof.sunlet (D : Law) (z : D.strict = false) (m : D.model ≠ .JC) :
    let Q := exampleSignal sunData tips
    sunData.active D ∧ D.channels tips (halfOn tips) ∧ singleTree 4 D Q ∧
    (∀ s : Finset Taxon, s.Nonempty → splitSpectrum Q s =
      if s = lower ∨ s = upper then kim (1/2) 1
      else if s = ({0,1,2,3} : Finset Taxon) then kim (5/16) (1/4)
      else halfOn tips s) ∧
    (∀ T : Law, Q ∉ T.slice displayLeft one ∧ Q ∉ T.slice displayRight one) := by
  intro Q
  have h : sunLayout.legal D (fun _ => sunData) (halfOn tips) :=
    ⟨half_channels D tips,fun _ => sun_active z m⟩
  have v : singleTree 4 D Q := by
    rw [show Q = _ from sun_signal.symm]
    exact (Proof.criterion _ _ _ z _ _ h).mpr ⟨fun _ => sun.edge,fun _ => sun_reduced,
      by rw [sun_joined];exact sun_ok z m⟩
  obtain ⟨T,k,e⟩ := Proof.assembly sunLayout D _ _ h (fun _ => sun.edge) (fun _ => sun_reduced)
  rw [sun_signal,sun_joined] at e
  rw [sun_joined] at k
  have u (s : Finset Taxon) (n : s.Nonempty) : splitSpectrum Q s = sunChannel s := by
    rw [show Q = _ from e,split_one_ext k n]
  refine ⟨sun_active z m,half_channels _ _,v,u,fun A => ?_⟩
  have p : kim (1/2) 1 ≠ identity := by
    intro f
    have y := congrFun f ((1,0) : Character)
    norm_num [kim,identity] at y
  have lower_s : lower ∈ supported Q := in_supported.mpr
    ⟨by decide,by rw [u _ (by decide),sunChannel,ite_eq_left (Or.inl rfl)];exact p⟩
  have upper_s : upper ∈ supported Q := in_supported.mpr
    ⟨by decide,by rw [u _ (by decide),sunChannel,ite_eq_left (Or.inr rfl)];exact p⟩
  exact ⟨fun b => (by decide : lower ∉ displayLeft) (trim_necessary (by decide) b lower_s),
    fun b => (by decide : upper ∉ displayRight) (trim_necessary (by decide) b upper_s)⟩

end
end BoundaryTrees
