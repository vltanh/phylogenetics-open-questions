module

public import SpectralRecovery.LayerData
public import SpectralRecovery.Loads

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

variable {E F I P : Type} [Fintype P] [LinearOrder P]

private lemma rename_load (B : Batch P) (x : P → E) (f : E → F) (hf : Function.Injective f) :
    B.load (f ∘ x) = B.load x := by
  funext i
  simp [Batch.load,hf.eq_iff]

namespace Plan
variable [Fintype E] {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)

lemma at_first (e : E) : A.atPop (A.first e) = e := by
  apply A.order.injective
  simpa using A.ordered.1 (A.order e)

lemma placed (f : Placement G H) :
    A.eligible H (f.val ∘ A.atPop) ∧ A.slopes H (f.val ∘ A.atPop) = A.slopes G A.atPop := by
  refine ⟨⟨fun p => f.property.2.1.1 _,fun e c h => ?_⟩,?_⟩
  · rw [Function.comp_apply,A.at_first]
    exact f.property.2.1.2 e c h
  funext i
  unfold slopes Batch.slope
  rw [rename_load A.batch A.atPop f.val f.property.1]
  simp [f.property.2.2]

/-- `lem:select` The matching slope vector selects exactly the placements of the source populations. -/
theorem selected_placements (y : P → F) :
    A.eligible H y ∧ A.slopes H y = A.slopes G A.atPop ↔
    ∃ f : Placement G H, f.val ∘ A.atPop = y := by
  constructor
  · rintro ⟨hy,hs⟩
    obtain ⟨hr,hl⟩ := A.batch.slope_load A.atPop y (G.rate ∘ A.atPop) (H.rate ∘ y)
      (fun i => G.positive _) hs.symm
    have h := A.batch.load_classes _ _ y A.ordered ((rename_load A.batch A.atPop A.order
      A.order.injective).trans hl)
    let f : E → F := y ∘ A.first
    have inj : Function.Injective f := by
      intro e t et
      apply A.order.injective
      apply h.1
      simpa [f] using et
    have ok : aligns G H f := by
      refine ⟨inj, ⟨?_,hy.2⟩,?_⟩
      · intro e
        simpa [f,A.at_first] using hy.1 (A.first e)
      · intro e
        simpa [f,A.at_first] using (congrFun hr (A.first e)).symm
    refine ⟨⟨f,ok⟩,?_⟩
    funext i
    simpa [f] using (h.2 i).symm
  · rintro ⟨f,rfl⟩
    exact A.placed H f

private lemma rename_exposure (s : P → ℕ) (u : P → ℝ) (f : Placement G H) :
    exposure s u (f.val ∘ A.atPop) (H.rate ∘ (f.val ∘ A.atPop)) =
    exposure s u A.atPop (G.rate ∘ A.atPop) := by
  simp [exposure,population,f.property.1.eq_iff,f.property.2.2]

lemma renamed (f : Placement G H) :
    A.kernel H (f.val ∘ A.atPop) = A.kernel G A.atPop := by
  unfold kernel
  rw [A.rename_exposure H _ _ f,A.rename_exposure H _ _ f]
  simp [f.property.2.2]

lemma kernel_pos : 0 < A.kernel G A.atPop := by
  exact mul_pos (prod_pos (fun _ _ => pow_pos (G.positive _) _)) (Real.exp_pos _)

end Plan

end
end SpectralRecovery.Packets
