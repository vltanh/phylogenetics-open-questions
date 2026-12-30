module

public import SpectralRecovery.Placement
public import SpectralRecovery.Tensor

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

namespace Plan
variable {E F I P : Type} [Fintype P] [LinearOrder P] [Fintype E] [Fintype I]
variable {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P) (H : Layers F)

private lemma routes_placement (f : Placement G H) :
    A.routes H (f.val ∘ A.atPop) = ∏ i, C.vector H f i ^ n i := by
  let v (i : Option I) : ℝ := i.elim 1 (C.vector H f)
  calc
    A.routes H (f.val ∘ A.atPop) = ∏ p, v (A.label p) := by
      apply prod_congr rfl
      intro p _
      cases h : A.label p with
      | none => simp [v]
      | some i =>
        obtain ⟨u,w⟩ := A.crossing p i h
        simp [v,u,w,Cover.vector]
    _ = ∏ i : Option I, ∏ p ∈ univ.filter (fun p => A.label p = i), v i :=
      (prod_fiberwise_of_maps_to' (fun _ _ => mem_univ _) v).symm
    _ = _ := by
      rw [Fintype.prod_option]
      simp [v,prod_const,A.multiplicity]

variable [Fintype F]

/-- `lem:select` Grouped density weights factor into a common waiting term and transition powers. -/
theorem trial_coefficient :
    coefficient (A.slopes H) (A.weight H) (A.slopes G A.atPop) =
    A.kernel G A.atPop * C.trials H n := by
  symm
  unfold Cover.trials coefficient
  rw [Finset.mul_sum]
  have inj : Function.Injective (fun f : Placement G H => f.val ∘ A.atPop) := by
    intro f g h
    apply Subtype.ext
    funext e
    simpa [A.at_first] using congrFun h (A.first e)
  apply Fintype.sum_of_injective _ inj
  · intro y hy
    by_cases hs : A.slopes H y = A.slopes G A.atPop
    · have he : ¬ A.eligible H y := fun e => hy ((A.selected_placements H y).mp ⟨e,hs⟩)
      simp [weight,he]
    · simp [hs]
  intro f
  have h := A.placed H f
  rw [ite_eq_left h.2,weight,ite_eq_left h.1,A.renamed H f,A.routes_placement H f]

/-- `lem:select` Prefix equality on a single open box forces equality of the transition power sums. -/
theorem observed_trials (h : A.Visible H) : C.trials G n = C.trials H n := by
  obtain ⟨a,b,hab,eq⟩ := h
  apply mul_left_cancel₀ A.kernel_pos.ne'
  rw [← A.trial_coefficient G, ← A.trial_coefficient H]
  exact box_coefficients _ _ _ _ _ a b hab eq

end Plan

end
end SpectralRecovery.Packets
