module

public import NetworkNodalBounds.Graph

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

variable {G H : Network n}
structure Relabel (G H : Network n) (e : G.Vertex ≃ H.Vertex) : Prop where
  root : e G.root = H.root
  leaf : ∀ i, e (G.label i) = H.label i
  edge : ∀ u v, G.arc u v = H.arc (e u) (e v)

namespace Relabel
variable {e : G.Vertex ≃ H.Vertex} (h : Relabel G H e)
include h


theorem symm : Relabel H G e.symm :=
  ⟨e.symm_apply_eq.mpr h.root.symm, fun i => e.symm_apply_eq.mpr (h.leaf i).symm,
    fun u v => by rw [h.edge]; simp⟩

theorem path {u v : G.Vertex} {p : List G.Vertex} (hp : G.IsPath u v p) :
    H.IsPath (e u) (e v) (p.map e) := by
  refine ⟨by simp [hp.1], by simp [hp.2.1], (chain_iff _).mp ?_⟩
  rw [List.isChain_map]
  simpa only [h.edge] using hp.chain

theorem reach (u v : G.Vertex) : G.Reaches u v ↔ H.Reaches (e u) (e v) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,h.path hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨_,by simpa only [Equiv.symm_apply_apply] using h.symm.path hp⟩

theorem dom {u v : G.Vertex} (d : G.dominates u v) : H.dominates (e u) (e v) := by
  intro p hp
  have hh := h.symm.path hp
  rw [h.symm.root,Equiv.symm_apply_apply] at hh
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (d _ hh)
  rwa [← he,Equiv.apply_symm_apply]

theorem lcsa (i j : Fin n) (u : G.Vertex) :
    G.IsLCSA i j u ↔ H.IsLCSA i j (e u) := by
  have dom (v w) : G.dominates v w ↔ H.dominates (e v) (e w) :=
    ⟨h.dom,fun x => by simpa using h.symm.dom x⟩
  have main (v) : G.IsCommonSemistrict i j v ↔ H.IsCommonSemistrict i j (e v) := by
    unfold Network.IsCommonSemistrict Network.IsStrictAncestor
    change (_ ∧ _ ∧ (_ ∧ G.dominates v (G.label i) ∨ _ ∧ G.dominates v (G.label j))) ↔
      _ ∧ _ ∧ (_ ∧ H.dominates (e v) (H.label i) ∨ _ ∧ H.dominates (e v) (H.label j))
    simp only [h.reach,dom,h.leaf]
  unfold Network.IsLCSA
  rw [main,← e.forall_congr_right]
  simp only [main,h.reach]

theorem split_le (g : G.Valid) (i j : Fin n) : H.split i j ≤ G.split i j := by
  obtain ⟨v,p,hv,hp,he⟩ := split_entry g i j
  apply Nat.sInf_le
  exact ⟨e v,p.map e,(h.lcsa _ _ _).mp hv,by rw [← h.leaf];exact h.path hp,by simpa using he⟩

theorem split (g : G.Valid) (t : H.Valid) (i j : Fin n) : G.split i j = H.split i j :=
  (h.symm.split_le t _ _).antisymm (h.split_le g _ _)

theorem depth (i : Fin n) : G.depth i = H.depth i := by
  unfold Network.depth
  congr 1
  ext d
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p.map e,by rw [← h.root,← h.leaf];exact h.path hp,by simpa using he⟩
  rintro ⟨p,hp,he⟩
  exact ⟨p.map e.symm,by rw [← h.symm.root,← h.symm.leaf];exact h.symm.path hp,by simpa using he⟩

end Relabel

end NetworkNodalBoundsChallenge
