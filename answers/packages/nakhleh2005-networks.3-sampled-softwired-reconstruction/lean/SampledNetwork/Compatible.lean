module

public import SampledNetwork.Restore
public import SampledNetwork.Displays

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}


namespace Network
variable [Fintype X] [DecidableEq X] [DecidableEq V] [DecidableEq W]

lemma smaller_displays (eq : N.restrictions univ = M.restrictions univ) :
    N.support ⊆ M.support := by
  intro p hp
  obtain ⟨s,hs,m⟩ := mem_biUnion.mp hp
  obtain ⟨A,hA,rfl⟩ := mem_image.mp m
  have tree : N.projectedClusters s univ ∈ M.restrictions univ := by
    rw [← eq]
    exact mem_image.mpr ⟨s,hs,rfl⟩
  obtain ⟨r,hr,e⟩ := mem_image.mp tree
  have same : N.projectedClusters s A = M.projectedClusters r A := by
    ext C
    rw [projection (subset_univ _),projection (subset_univ _),e]
  exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨A,hA,congrArg (Prod.mk A) same.symm⟩⟩

end Network

namespace Proof

/-- Theorem `thm:compatible`. Temporal tree-child models fitting the same sufficient reports coincide. -/
theorem compatible_models {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X) (hn : N.binaryTreeChild) (hm : M.binaryTreeChild)
    (τ : V → ℕ) (σ : W → ℕ) (tn : N.temporal τ) (tm : M.temporal σ)
    (Q : Finset (Duo X)) (a : N.required ⊆ Q) (b : Q ⊆ N.possible)
    (c : M.required ⊆ Q) (d : Q ⊆ M.possible) : N.isomorphic M := by
  have e := (decode_pairs N hn.core τ tn Q a b).symm.trans (decode_pairs M hm.core σ tm Q c d)
  have iso := compressed_identification N M hn.core hm.core τ σ tn tm e
  have disp := (displays_iff N M hn.core hm.core τ σ tn tm).mpr iso
  exact temporal_reconstruction N M hn hm τ σ tn tm
    (Subset.antisymm (Network.smaller_displays disp) (Network.smaller_displays disp.symm))

end Proof

end

end SampledNetwork
