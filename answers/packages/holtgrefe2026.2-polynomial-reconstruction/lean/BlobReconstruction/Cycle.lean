module

public import BlobReconstruction.Inputs

@[expose] public noncomputable section

open BlobReconstruction Finset

namespace BlobReconstructionProof
theorem cycle_intersection {V J : Type*} (T : SimpleGraph V) (ht : T.Connected)
    (ring : J → Set V) (ne : ∀ i, (ring i).Nonempty)
    (cover : ∀ u v, T.Adj u v → ∃ i, u ∈ ring i ∧ v ∈ ring i)
    (i j : J) :
    Relation.ReflTransGen (fun a b => (ring a ∩ ring b).Nonempty) i j := by
  let R (a b : J) := (ring a ∩ ring b).Nonempty
  obtain ⟨u, hu⟩ := ne i
  obtain ⟨v, hv⟩ := ne j
  have path := (SimpleGraph.reachable_iff_reflTransGen u v).mp (ht.preconnected u v)
  have go (w : V) (p : Relation.ReflTransGen T.Adj u w) :
      ∃ a, w ∈ ring a ∧ Relation.ReflTransGen R i a := by
    induction p with
    | refl => exact ⟨i, hu, .refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨a, ha, pa⟩ := ih
      obtain ⟨b, hb, hc⟩ := cover x y hxy
      exact ⟨b, hc, pa.tail ⟨x, ha, hb⟩⟩
  obtain ⟨a, ha, pa⟩ := go v path
  exact pa.tail ⟨v, ha, hv⟩

/-- In a bridgeless region the arms of a receiving vertex incident to a
pendant leaf cannot have the same parent if the region has a third vertex. -/
theorem terminal_no_parallel {V : Type*} (T : SimpleGraph V)
    (bridgeless : ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty →
      ∀ u ∈ A, ∀ v ∉ A, T.Adj u v → ∃ a ∈ A, ∃ b ∉ A, T.Adj a b ∧ (a ≠ u ∨ b ≠ v))
    (r p z : V) (hr : z ≠ r) (hz : z ≠ p)
    (out : ∃ u ∈ ({r,p} : Set V), ∃ v ∉ ({r,p} : Set V), T.Adj u v)
    (singleParent : ∀ b, T.Adj r b → b = p)
    (trivalent : ∀ b c, T.Adj p b → T.Adj p c → b ≠ r → c ≠ r → b = c) : False := by
  obtain ⟨u, hu, v, hv, huv⟩ := out
  obtain ⟨a, ha, b, hb, hab, hne⟩ := bridgeless _ ⟨r, Set.mem_insert ..⟩
    ⟨z, by simp [hr,hz]⟩ u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv ha hb
  have up := hu.resolve_left (fun h => hv.2 (singleParent _ (h ▸ huv)))
  have ap := ha.resolve_left (fun h => hb.2 (singleParent _ (h ▸ hab)))
  subst a u
  exact (hne.resolve_left (not_not.mpr rfl)) (trivalent _ _ hab huv hb.1 hv.1)
end BlobReconstructionProof
