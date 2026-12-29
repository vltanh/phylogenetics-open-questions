module

public import OneComponentNormal.GraphPaths

@[expose] public noncomputable section

namespace OneComponentNormal.Network

open Core
variable {X : Finset ℕ} {k : ℕ} {G H : Network X k} {f g : G.V → Core}

theorem iso_of_read {g : H.V → Core}
    (hf : G.Read f) (hg : H.Read g) (he : f G.root = g H.root) : G.Iso H := by
  have hm : G.verts.map f = H.verts.map g := by rw [← hf.nodes_eq, ← hg.nodes_eq, he]
  have : Nonempty H.V := ⟨H.root⟩
  let back := Function.invFunOn g {w | w ∈ H.verts}
  have hinj : Set.InjOn g {w | w ∈ H.verts} := fun _ ha _ hb => hg.injective _ ha _ hb
  have inv (w : H.V) (hw : w ∈ H.verts) : back (g w) = w := hinj.leftInvOn_invFunOn hw
  have unmap (s : Multiset H.V) (hs : ∀ w ∈ s, w ∈ H.verts) :
      (s.map g).map back = s := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (fun w hw => inv w (hs w hw))).trans (Multiset.map_id' _)
  refine ⟨back ∘ f, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, he]
    exact inv _ H.root_mem
  · rw [← Multiset.map_map, hm]
    exact unmap _ fun _ hw => hw
  · intro v hv
    have hv' := Multiset.mem_map_of_mem f hv
    rw [hm] at hv'
    obtain ⟨w, hw, hgw⟩ := Multiset.mem_map.mp hv'
    rw [Function.comp_apply, ← hgw, inv _ hw]
    obtain ⟨ha, hb, hc⟩ := hg w hw
    rw [hgw] at ha hb hc
    refine ⟨?_, hb.symm.trans (hf v hv).2.1, hc.symm.trans (hf v hv).2.2⟩
    rw [← Multiset.map_map, ← (hf v hv).1, ha]
    exact (unmap _ fun _ hu => child_mem hw hu).symm

/-- `lem:iso` Rooted network isomorphism is equality of canonical root terms. -/
theorem iso_iff_root {X : Finset ℕ} {k : ℕ} {G H : Network X k}
    {f : G.V → Core} {g : H.V → Core}
    (hf : G.Read f) (hg : H.Read g)
    (hc : (f G.root).Canonical) (hd : (g H.root).Canonical) :
    G.Iso H ↔ f G.root = g H.root := by
  refine ⟨?_, iso_of_read hf hg⟩
  rintro ⟨p, hp, hm, he⟩
  have hgp : G.Read (g ∘ p) := by
    intro v hv
    have hv' := Multiset.mem_map_of_mem p hv
    rw [hm] at hv'
    obtain ⟨ha, hb, htax⟩ := hg _ hv'
    rw [(he v hv).1, Multiset.map_map] at ha
    exact ⟨ha, hb.trans (he v hv).2.1, htax.trans (he v hv).2.2⟩
  have heq : (g ∘ p) G.root = g H.root := congrArg g hp
  exact (hf.unique hgp hc (heq.symm ▸ hd)).trans heq

end OneComponentNormal.Network
